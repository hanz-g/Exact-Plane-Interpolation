import EPI.MomentPrefix

/-! The defect bound via leading coefficients. The map keeps only levels between each ordered capacity and the corresponding column cap. -/

namespace EPI.Moment
noncomputable section
set_option autoImplicit false
open Finset

open Module LinearMap
variable {K X : Type*} [Field K] [CharZero K] [AddCommGroup X] [Module K X]
    {a : ℕ} {R T : ℕ → ℤ}

abbrev Coefficients (K X : Type*) [Field K] [AddCommGroup X] [Module K X] :=
  ℕ → ℤ → X →ₗ[K] K

structure Leading (a : ℕ) (R T : ℕ → ℤ) (c : Coefficients K X) : Prop where
  top : ∀ x : X, x ≠ 0 → ∃ p : ℤ,
    (∃ j, j < a ∧ c j p x ≠ 0) ∧
    (∀ j, j < a → R j < p → c j p x = 0) ∧
    (∀ k, k < a → p ≤ T k → moment a (fun j => c j p x) k = 0)

abbrev Free (a : ℕ) (R T : ℕ → ℤ) :=
  Σ i : Fin a, Fin ((R i.val - ordered a T i).toNat)

def record (a : ℕ) (R T : ℕ → ℤ) (c : Coefficients K X) : X →ₗ[K] (Free a R T → K) :=
  LinearMap.pi fun y : Free a R T =>
    c y.1.val (ordered a T y.1+1+y.2.val)

def excess (a : ℕ) (R T : ℕ → ℤ) : ℕ :=
  ∑ i : Fin a, (R i.val-ordered a T i).toNat

def shortage (a : ℕ) (R T : ℕ → ℤ) : ℕ :=
  ∑ i : Fin a, (ordered a T i-R i.val).toNat

variable {c : Coefficients K X}

omit [CharZero K] in
theorem recorded {x : X} (u : record a R T c x = 0) {i : Fin a} {p : ℤ}
    (b : ordered a T i < p) (g : p ≤ R i.val) : c i.val p x = 0 := by
  let y : Free a R T := ⟨i,⟨(p-ordered a T i-1).toNat,by omega⟩⟩
  have e := congrFun u y
  change c i.val (ordered a T i+1+↑(p-ordered a T i-1).toNat) x = 0 at e
  rwa [show ordered a T i+1+↑(p-ordered a T i-1).toNat = p by omega] at e

theorem Leading.injective (h : Leading a R T c) : Function.Injective (record a R T c) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x v
  by_contra n
  obtain ⟨p,⟨j,y,w⟩,r,t⟩ := h.top x n
  let rows := (range a).filter fun i => p ≤ T i
  apply w
  apply prefix_zero (rows:=rows) (fun i => c i p x) (filter_subset ..) _ _ j y
  · intro i u
    obtain ⟨b,h⟩ := mem_filter.mp u
    exact t i (mem_range.mp b) h
  · intro i z e
    rcases lt_or_ge (R i) p with k|k
    · exact r i e k
    have q : ¬ p ≤ ordered a T ⟨i,e⟩ := by
      rw [ordered_iff,above,← range_eq_Ico]
      exact not_lt.mpr z
    exact recorded v (lt_of_not_ge q) k

theorem Leading.bound (h : Leading a R T c) : finrank K X ≤ excess a R T := by
  have u := LinearMap.finrank_le_finrank_of_injective h.injective
  simpa only [finrank_pi,Free,Fintype.card_sigma,Fintype.card_fin,excess] using u

end
end EPI.Moment
