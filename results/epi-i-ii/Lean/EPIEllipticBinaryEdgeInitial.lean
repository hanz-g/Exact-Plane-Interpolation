import EPIEllipticBinaryEdgePeriod

/-! The extreme entries of any initial form obey the period relation in the residue field. -/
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
local notation "L₁" => PowerSeries (LaurentSeries K)
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable {L P : (PowerSeries K)ˣ} {i : Fin (n+1)} {v : ℤ}
variable {k : ℕ} {u : ℤ → K}

def initialValues (N : ℤ) (P : P₀ˣ) (A : Fin (n+1) → ℤ → L₀) (r : ℤ)
    (i : Fin (n+1)) (v : ℤ) := readCoeff K r (valueAt N P A i v)

theorem Base.initial_boundary (a : Base (2*m) N (point L) A) (P : P₀ˣ)
    {r : ℤ} (w : ∀ j d, A j d ≠ 0 → r ≤ (A j d).order) (i : Fin (n+1)) :
    initialValues N P A r i.rev m = constantCoeff (period (2*m) L P).val *
      initialValues N P A r i (-(m:ℤ)) := by
  rw [initialValues,initialValues,a.value_boundary]
  apply read_point
  intro t
  have u : A i (-(m:ℤ)) ≠ 0 := right_ne_zero_of_mul t
  rw [(order_at u P N).2]
  exact w _ _ u

theorem Expansion.silent [CharZero K] {U : Fin (n+1) → L₁}
    (g : Expansion N (point P) A U) (r : ℤ) (i : Fin (n+1))
    (z : ∀ k : ℕ, k < m → coeff k (U i) = 0) :
    Silent N m (initialValues N P A r i) := by
  intro k hk
  have b : HasSum (fun v => ((v+N:ℤ):L₀)^k * valueAt N P A i v) 0 := by
    have y := (g i k).mul_right (k.factorial : L₀)
    rw [z k hk,zero_mul] at y
    apply y.congr_fun
    intro d
    rw [moment,valueAt]
    have f : (k.factorial : L₀) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    field_simp
  have t := b.map (readCoeff K r) (read_continuous r)
  rw [map_zero] at t
  apply t.congr_fun
  intro v
  have y := map_zsmul (readCoeff K r) ((v+N)^k) (valueAt N P A i v)
  simpa only [initialValues,Function.comp_apply,zsmul_eq_mul,Int.cast_pow] using y.symm

end
end EPI.Elliptic.Binary
