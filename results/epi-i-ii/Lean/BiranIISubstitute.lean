import BiranIIChartChoices

/-! Realize every corner upper bound by a single configuration
    of all incoming blocks. The points will be separated when
    this instance is opened on the product chart. -/
namespace BiranII
open Module
noncomputable section
variable {K A V U ι : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [IsDomain A] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {J : ι → Type*} [∀ i, Fintype (J i)] [Fintype ι] [DecidableEq ι]
  (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A)
  (T : Frame K A) (u : ι → U) (n : ∀ i, J i → ℕ)
  (p : ∀ i, J i → K × K) (k : ι → ℕ)

def replacementBudget (t : ℤ) : Prop :=
  faceBudget (fun i => fatAt ev C (u i) (k i))
    (fun i => fatAt ev C (u i) (k i+1))
    (fun i => leftCharge (n i) (p i) (k i))
    (fun i => (planeDim (n i) (p i) (k i) : ℤ)) ⊤ Finset.univ t

theorem simultaneous_instance [Nonempty U]
    (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z)) (hp : ∀ i, Function.Injective (p i))
    {t : ℤ} (b : replacementBudget ev C u n p k t) :
    ∃ x : ∀ i, J i → U,
      (finrank K (common (fun i => fatAtMany ev C (n i) (x i)) Finset.univ) : ℤ) ≤ t := by
  let L i := fatAt ev C (u i) (k i)
  let H i := fatAt ev C (u i) (k i+1)
  let a i := leftCharge (n i) (p i) (k i)
  let g i := (planeDim (n i) (p i) (k i) : ℤ)
  let D : ∀ i, (J i → U) → Submodule K V := fun i => fatAtMany ev C (n i)
  have h : ∀ i, canChoose L H a g D i := by
    intro i γ _ W
    exact choose_many ev C T (u i) (n i) (p i) (k i) sep ht (hp i) W
  obtain ⟨x,hx⟩ := budget_propagate L H a g D h Finset.univ Unit
    (fun _ => ⊤) (fun _ => t) (fun _ => b)
  refine ⟨x,?_⟩
  have e := hx ()
  rw [top_inf_eq] at e
  exact e

end
end BiranII
