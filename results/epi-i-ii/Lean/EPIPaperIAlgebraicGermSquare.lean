import EPIPaperIAlgebraicGermPivot

/-! Keep the original equations as rows while completing a surjective system by coordinate functions. -/
namespace EPI.Incidence.Coble.AlgebraicGerm
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Implicit
open EPI.Incidence.Coble.MarkedSmooth
open IsLocalRing
universe u
variable {K : Type u} [Field K] {ι κ : Type}
variable {F : κ → Expression ι} {x : ι → K}

variable [Fintype ι] [Fintype κ]

theorem count (h : Function.Surjective (differential F x)) : Fintype.card κ ≤ Fintype.card ι := by
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_surjective h

theorem square_aux (m : ℕ) (d : Fintype.card ι ≤ m + Fintype.card κ)
    (h : Function.Surjective (differential F x)) :
    ∃ (β : Type) (_ : Fintype β) (G : β → Expression ι) (e : κ → β),
      (∀ i, G (e i) = F i) ∧ Function.Bijective (differential G x) := by
  induction m generalizing κ with
  | zero =>
    have u : Fintype.card ι = Fintype.card κ := le_antisymm (by simpa using d) (count h)
    have r := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=differential F x) (by simp only [Module.finrank_pi,u])).mpr h
    exact ⟨κ,inferInstance,F,id,fun _ => rfl,r,h⟩
  | succ m ih =>
    by_cases n : Function.Injective (differential F x)
    · exact ⟨κ,inferInstance,F,id,fun _ => rfl,n,h⟩
    obtain ⟨j,t⟩ := cut h n
    obtain ⟨β,w,G,e,a,b⟩ := ih (κ:=Option κ) (by rw [Fintype.card_option]; omega) t
    exact ⟨β,w,G,e ∘ some,fun i => a (some i),b⟩

theorem square (h : Function.Surjective (differential F x)) :
    ∃ (β : Type) (_ : Fintype β) (G : β → Expression ι) (e : κ → β),
      (∀ i, G (e i) = F i) ∧ Function.Bijective (differential G x) :=
  square_aux (Fintype.card ι) (Nat.le_add_right _ _) h

theorem equal_size (h : Function.Bijective (differential F x)) :
    Fintype.card ι = Fintype.card κ := by
  simpa only [Module.finrank_pi] using (LinearEquiv.ofBijective _ h).finrank_eq

end
end EPI.Incidence.Coble.AlgebraicGerm
