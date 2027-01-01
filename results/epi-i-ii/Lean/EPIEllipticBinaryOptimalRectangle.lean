import EPIEllipticBinarySquareRead

/-! Dimension forces the sharp lower bound for rectangles. Nonresonance attains it in every extension. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable [CharZero K]
variable (q : 0 < h) (p : 0 < n) (e : 2*N = n+h)
variable (L P : (PowerSeries K)ˣ)
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {l : ℕ → ℤ}
open LinearMap Module
open scoped TensorProduct

omit [CharZero K] in
theorem necessary_orders
    (z : Function.Injective (readJet (fun _ => (m:ℤ)) (extendRows S (waveLinear q p e L P)))) :
    h ≤ 2*m := by
  have a := finrank_le_finrank_of_injective z
  rw [finrank_baseChange,finrank_pi,rectangle_card] at a
  have b : (n+1)*h.toNat ≤ (n+1)*(2*m) := by
    rw [← (base_dimension q e (point L)).2,← mul_assoc,mul_comm (n+1) 2,mul_assoc]
    exact Nat.mul_le_mul_left 2 a
  have := Nat.le_of_mul_le_mul_left b (by omega)
  omega

theorem rectangle_iff (c : h = 2*m → constantCoeff (period h L P).val ^ 2 ≠ 1) :
    Function.Injective (readJet (fun _ => (m:ℤ)) (extendRows S (waveLinear q p e L P))) ↔
    h ≤ 2*m := by
  refine ⟨necessary_orders q p e L P,?_⟩
  intro b
  rcases b.eq_or_lt with b|a
  · subst h
    exact (square_bijective p L P (by omega) e (c rfl)).1
  exact extended_jets q p e L P (by intro i _;omega)

end
end EPI.Elliptic.Binary
