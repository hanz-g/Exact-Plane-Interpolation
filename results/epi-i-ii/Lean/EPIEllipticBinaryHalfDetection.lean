import EPIEllipticBinaryOrderAtPoint

/-! Uniform Taylor detection in floor(h/2)+1 orders, including the even-height boundary. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
local notation "L₁" => PowerSeries (LaurentSeries K)
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable {L P : (PowerSeries K)ˣ} {i : Fin (n+1)} {v : ℤ}

theorem half_detection [CharZero K] (q : 0 < h) (p : 0 < n) (e : 2*N = n+h)
    (a : Base h N (point L) A) {U : Fin (n+1) → L₁} (g : Expansion N (point P) A U)
    (z : ∀ i k, k ≤ h.toNat / 2 → coeff k (U i) = 0) :
    A = 0 := by
  by_contra ne
  obtain ⟨r,⟨i,v,b,t⟩,w⟩ := a.minimum q e ne
  obtain ⟨nz,l⟩ := order_at b P N
  have x := HahnSeries.leadingCoeff_ne_zero.mpr nz
  rw [HahnSeries.leadingCoeff_eq,l,t] at x
  apply x
  apply separate_at (s:=closedStrip h N i.val) N r (valueAt N P A i)
    (fun d => a.leading_support q p w) _ v
  intro k hk
  have bound := hk.trans_le (closed_card h N i.val)
  have y := (g i k).mul_right (k.factorial : L₀)
  rw [z i k (by omega), zero_mul] at y
  apply y.congr_fun
  intro d
  rw [moment,valueAt]
  have f : (k.factorial : L₀) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

end
end EPI.Elliptic.Binary
