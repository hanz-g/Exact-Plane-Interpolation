import EPIPaperICommonSymmetricDirectionReciprocity

/-! The required direction length follows from the exact floor profile, including both truncations -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Polynomial
variable {A : Type u} [CommRing A] {J : Ideal A} {u₀ : ℕ → ℕ}
variable {k m d : ℕ} {p : A[X]}


theorem order_step {q p : ℕ} (h : q ≤ d*p) (a b i : ℕ) :
    order q p a b (i+1) ≤ order q p a b i + d := by
  unfold order
  by_cases g : p = 0
  · simp [g]
  have t : q*(a-i) ≤ q*(a-(i+1)) + d*p := by
    calc
      _ ≤ q*(a-(i+1)+1) := Nat.mul_le_mul_left _ (by omega)
      _ = q*(a-(i+1)) + q := by rw [Nat.mul_add,Nat.mul_one]
      _ ≤ _ := Nat.add_le_add_left h _
  have k := Nat.div_le_div_right (c:=p) t
  rw [Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero g)] at k
  omega

theorem flag_direction {V : ModuleCat.{u} A} {q p : ℕ} (hq : q ≤ d*p) (a n : ℕ)
    (b c : Module.Basis Bool A V) (h : c.repr (b false) true ∈ J ^ d)
    {v w : Fin (m+1) → A} (r : write b m v = write c m w) :
    v ∈ flag J (order q p a n) m ↔ w ∈ flag J (order q p a n) m :=
  direction_iff (mono_order p q a n) (order_step hq a n) b c h r

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
