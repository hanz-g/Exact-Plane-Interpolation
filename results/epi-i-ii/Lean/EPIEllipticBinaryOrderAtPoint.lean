import EPIEllipticBinaryFiniteSeparation

/-! At a marked unit, multiplication by the monomial value preserves the leading order. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable {L P : (PowerSeries K)ˣ} {i : Fin (n+1)} {v : ℤ}

def valueAt (N : ℤ) (P : P₀ˣ) (A : Fin (n+1) → ℤ → L₀)
    (i : Fin (n+1)) (v : ℤ) :=
  (point P).val^(v+N) * A i v

theorem order_at (w : A i v ≠ 0) (P : P₀ˣ) (N : ℤ) :
    valueAt N P A i v ≠ 0 ∧ (valueAt N P A i v).order = (A i v).order := by
  have x := zpow_ne_zero (v+N) (point P).ne_zero
  unfold valueAt
  exact ⟨mul_ne_zero x w,by
    rw [HahnSeries.order_mul x w,order_power,order_point,mul_zero,zero_add]⟩

theorem Base.leading_support (q : 0 < h) (p : 0 < n)
    (a : Base h N (point L) A) {r : ℤ} (w : ∀ j d, A j d ≠ 0 → r ≤ (A j d).order)
    (b : readCoeff K r (valueAt N P A i v) ≠ 0) :
    v ∈ closedStrip h N i.val := by
  have nz : A i v ≠ 0 := by
    intro y
    exact b (by rw [valueAt,y,mul_zero,map_zero])
  have t : (valueAt N P A i v).order ≤ r := HahnSeries.order_le_of_coeff_ne_zero b
  rw [(order_at nz P N).2] at t
  exact (closed_mem i.val).mpr
    ⟨a.centered q p nz (fun j d y => t.trans (w j d y)),
     Classical.byContradiction fun g => nz (a.support i v g)⟩

end
end EPI.Elliptic.Binary
