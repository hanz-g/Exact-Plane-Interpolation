import EPI.EndpointFinite

/-! Part II §6. Strict degree pieces of the affine polynomial ring and a
principal ideal. No convention for the degree of zero is needed. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

def cut (K : Type*) [Field K] (k : ℕ) : Submodule K (R K) :=
  range (polynomial K k)

instance cut_finite (k : ℕ) : Module.Finite K (cut K k) := by unfold cut; infer_instance

theorem cut_size (K : Type*) [Field K] (k : ℕ) : finrank K (cut K k) = tri k :=
  (LinearEquiv.ofInjective _ (polynomial_injective K k)).finrank_eq.symm.trans
    (lower_dimension K k)

theorem cut_zero (K : Type*) [Field K] : cut K 0 = ⊥ := by
  symm
  apply Submodule.eq_of_le_of_finrank_le bot_le
  rw [cut_size,finrank_bot]
  exact Nat.le_refl 0

theorem mem_cut : f ∈ cut K n ↔ f = 0 ∨ f.totalDegree < n := by
  cases n with
  | zero => simp [cut_zero]
  | succ n =>
    rw [cut,polynomial_range,mem_restrictTotalDegree,Nat.lt_succ_iff]
    exact ⟨Or.inr,fun e => e.elim (by rintro rfl; simp) id⟩

theorem pos_cut (a : f ≠ 0) : f ∈ cut K n ↔ f.totalDegree < n :=
  mem_cut.trans (or_iff_right a)

theorem extend (h : n ≤ k) : cut K n ≤ cut K k := by
  intro p a
  rw [mem_cut] at *
  exact a.imp_right (fun z => z.trans_le h)

theorem factor_cut (h : f ≠ 0) :
    f*g ∈ cut K n ↔ g ∈ cut K (n-f.totalDegree) := by
  by_cases e : g = 0
  · simp [e]
  rw [pos_cut (mul_ne_zero h e),pos_cut e,totalDegree_mul_of_isDomain h e]
  omega

def multiples (f : R K) (k : ℕ) := multiple f (cut K (k-f.totalDegree))

instance multi_finite (f : R K) (k : ℕ) : Module.Finite K (multiples f k) := by
  unfold multiples multiple
  infer_instance

theorem mem_multiples (h : f ≠ 0) :
    u ∈ multiples f n ↔ u ∈ cut K n ∧ f ∣ u := by
  rw [multiples,mem_multiple]
  constructor
  · rintro ⟨z,b,rfl⟩
    exact ⟨(factor_cut h).mpr b,dvd_mul_right ..⟩
  · rintro ⟨b,z,rfl⟩
    exact ⟨z,(factor_cut h).mp b,rfl⟩

theorem multi_size (h : f ≠ 0) (k : ℕ) :
    finrank K (multiples f k) = tri (k-f.totalDegree) :=
  (multiple_rank h _).trans (cut_size _ _)

end
end EPI.Adjoint
