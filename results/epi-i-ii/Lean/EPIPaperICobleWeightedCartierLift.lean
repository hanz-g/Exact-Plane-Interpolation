import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Paper I §13.3: the local (1,2)-weighted filtration and its leading
symbols do not depend on the admissible lifts of the old exceptional
generator and the old-component equation. This local algebra does not
assume or construct the actual global Cartier pair. -/
namespace EPIPaperI.CobleWeightedCartierLift
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def weightMonomials (U V : R) (n : ℕ) : Set R :=
  { x | ∃ a b : ℕ, n ≤ a + 2*b ∧ x = U^a * V^b }

def weightIdeal (U V : R) (n : ℕ) : Ideal R :=
  Ideal.span (weightMonomials U V n)

theorem weight_monomial (U V : R) (n a b : ℕ) (h : n ≤ a+2*b) :
    U^a * V^b ∈ weightIdeal U V n :=
  Ideal.subset_span ⟨a,b,h,rfl⟩

theorem weight_antitone (U V : R) : Antitone (weightIdeal U V) := by
  intro i j h
  apply Ideal.span_mono
  rintro x ⟨a,b,hab,rfl⟩
  exact ⟨a,b,h.trans hab,rfl⟩

theorem weight_mul_le (U V : R) (i j : ℕ) :
    weightIdeal U V i * weightIdeal U V j ≤ weightIdeal U V (i+j) := by
  unfold weightIdeal
  rw [Ideal.span_mul_span]
  apply Ideal.span_le.mpr
  rintro x ⟨u,⟨a,b,hab,rfl⟩,v,⟨c,d,hcd,rfl⟩,rfl⟩
  apply Ideal.subset_span
  refine ⟨a+c,b+d,by omega,?_⟩
  rw [pow_add,pow_add]
  ac_rfl

theorem mul_mem_weight {U V x y : R} {i j : ℕ}
    (hx : x ∈ weightIdeal U V i) (hy : y ∈ weightIdeal U V j) :
    x*y ∈ weightIdeal U V (i+j) :=
  weight_mul_le U V i j (Ideal.mul_mem_mul hx hy)

theorem pow_mem_weight {U V x : R} {i : ℕ} (hx : x ∈ weightIdeal U V i) (a : ℕ) :
    x^a ∈ weightIdeal U V (a*i) := by
  induction a with
  | zero =>
    simpa using (weight_monomial U V 0 0 0 (by decide))
  | succ a ha =>
    simpa only [pow_succ, Nat.succ_mul] using mul_mem_weight ha hx

private theorem U_one (U V : R) : U ∈ weightIdeal U V 1 := by
  simpa using (weight_monomial U V 1 1 0 (by decide))

private theorem V_two (U V : R) : V ∈ weightIdeal U V 2 := by
  simpa using (weight_monomial U V 2 0 1 (by decide))

theorem admissible_weight_lift_le (U V α β γ : R) (n : ℕ) :
    weightIdeal (α*U+β*V) (γ*V) n ≤ weightIdeal U V n := by
  change Ideal.span _ ≤ _
  apply Ideal.span_le.mpr
  rintro _ ⟨a,b,hab,rfl⟩
  have hu : α*U+β*V ∈ weightIdeal U V 1 :=
    (weightIdeal U V 1).add_mem
      ((weightIdeal U V 1).mul_mem_left α (U_one U V))
      ((weightIdeal U V 1).mul_mem_left β (weight_antitone U V (by decide) (V_two U V)))
  have hv : γ*V ∈ weightIdeal U V 2 :=
    (weightIdeal U V 2).mul_mem_left γ (V_two U V)
  apply weight_antitone U V hab
  simpa only [Nat.mul_one, Nat.mul_comm b 2] using
    (mul_mem_weight (pow_mem_weight hu a) (pow_mem_weight hv b))

/-- Admissible change of lifts U′=αU+βV and V′=γV with both diagonal
coefficients units. The two ideals, not just their radicals, agree. -/
theorem admissible_weight_lift_eq (U V α β γ : R) (hα : IsUnit α) (hγ : IsUnit γ)
    (n : ℕ) :
    weightIdeal (α*U+β*V) (γ*V) n = weightIdeal U V n := by
  obtain ⟨α',hα'⟩ := isUnit_iff_exists_inv'.mp hα
  obtain ⟨γ',hγ'⟩ := isUnit_iff_exists_inv'.mp hγ
  apply le_antisymm (admissible_weight_lift_le U V α β γ n)
  have hv : γ' * (γ*V) = V := by rw [← mul_assoc,hγ',one_mul]
  have hu : α'*(α*U+β*V) + (-(α'*β*γ'))*(γ*V) = U := by
    calc
      _ = (α'*α)*U + (α'*β)*V - (α'*β)*((γ'*γ)*V) := by ring
      _ = _ := by simp [hα',hγ']
  have h := admissible_weight_lift_le (α*U+β*V) (γ*V) α' (-(α'*β*γ')) γ' n
  rwa [hu,hv] at h

theorem weight_leading_monomial_transport (U V α β γ : R) (a b : ℕ) :
    (α*U+β*V)^a*(γ*V)^b - α^a*γ^b*(U^a*V^b) ∈
      weightIdeal U V (a+2*b+1) := by
  let x := α*U+β*V
  let y := α*U
  have hy : y ∈ weightIdeal U V 1 := (weightIdeal U V 1).mul_mem_left α (U_one U V)
  have hδ : x-y ∈ weightIdeal U V 2 := by
    change (α*U+β*V) - α*U ∈ _
    rw [add_sub_cancel_left]
    exact (weightIdeal U V 2).mul_mem_left β (V_two U V)
  have hx : x ∈ weightIdeal U V 1 := by
    have h : x = y + (x-y) := by ring
    rw [h]
    exact (weightIdeal U V 1).add_mem hy (weight_antitone U V (by decide) hδ)
  have hp (j : ℕ) : x^j-y^j ∈ weightIdeal U V (j+1) := by
    induction j with
    | zero => simp
    | succ j hj =>
      have h₁ := mul_mem_weight hj hx
      have h₂ := mul_mem_weight (pow_mem_weight hy j) hδ
      have h₁' : (x^j-y^j)*x ∈ weightIdeal U V (j+1+1) := h₁
      have h₂' : y^j*(x-y) ∈ weightIdeal U V (j+1+1) := by
        simpa only [Nat.mul_one, Nat.add_assoc] using h₂
      rw [show x^(j+1)-y^(j+1) = (x^j-y^j)*x + y^j*(x-y) by rw [pow_succ,pow_succ]; ring]
      exact (weightIdeal U V _).add_mem h₁' h₂'
  have hv : γ*V ∈ weightIdeal U V 2 :=
    (weightIdeal U V 2).mul_mem_left γ (V_two U V)
  have h := mul_mem_weight (hp a) (pow_mem_weight hv b)
  rw [show a+1+b*2 = a+2*b+1 by omega] at h
  rw [show (α*U+β*V)^a*(γ*V)^b - α^a*γ^b*(U^a*V^b) =
    (x^a-y^a)*(γ*V)^b by dsimp only [x,y]; simp only [mul_pow]; ring]
  exact h

end
end EPIPaperI.CobleWeightedCartierLift
