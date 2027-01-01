import BiranIISimultaneousOrder
import BiranIISmoothDescent

/-! Exact dictionary for the simultaneous distinguished Rees opens
    and the individual exceptional tests of the interpolation proof. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} {L ι : Type*} [Field K] [CommRing A] [Algebra K A]
  [Field L] [Algebra A L] [IsFractionRing A L]
  [Fintype ι] (x : ι → A →ₐ[K] K) (n : ι → ℕ)

theorem simultaneous_at (hx : Function.Injective x) {a : A}
    (h : simultaneousOrder x n (algebraMap A L a)) (i : ι)
    {b : A} (hb : b ∈ atPoint (x i)) (hb' : b ≠ 0)
    (he : ∀ (r : ℕ) (c : A), b ^ r * c ∈ atPoint (x i) ^ (r+n i) → c ∈ atPoint (x i) ^ n i) :
    a ∈ atPoint (x i) ^ n i := by
  obtain ⟨s,g,hs⟩ := isolate_pair x hx i (x i) (fun j hj e => hj (hx e.symm))
  exact one_chart_order (x i) hs hb hb' he (h i s g b hb hb')

variable [Uncountable K] [IsAlgClosed K] [Algebra.FiniteType K A]
    [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [CharZero K] [Nonempty ι]

theorem simultaneous_iff (hx : Function.Injective x) (sm : smoothLift K A)
    (dim : ∀ p : A →ₐ[K] K, dimensionTwo p) (z : L) :
    simultaneousOrder x n z ↔ ∀ i, exceptionalOrder (atPoint (x i)) (n i) z := by
  have sep : ∀ a, (∀ p : A →ₐ[K] K, p a = 0) → a = 0 := affine_separates (K := K)
  constructor
  · intro h
    have hi : ∀ i, atPoint (x i) ≠ ⊥ := by
      intro i e
      obtain ⟨b,hb,hb',_⟩ := smooth_parameter (x i) sep sm dim
      rw [e,Submodule.mem_bot] at hb
      exact hb' hb
    obtain ⟨a,rfl⟩ := simultaneous_regular x n hx hi h
    intro i
    obtain ⟨b,hb,hb',he⟩ := smooth_parameter (x i) sep sm dim
    exact ideal_exceptional _ (simultaneous_at x n hx h i hb hb' (he _))
  intro h i s _ f hf hn
  exact Algebra.subset_adjoin (.inl (h i f hf hn))

end
end BiranII
