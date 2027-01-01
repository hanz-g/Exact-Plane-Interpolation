import BiranIIFiniteLocus
import BiranIIRestrictFat
import BiranIIPropagate

/-! A single tangent block supplies a common actual configuration for
    all of the finitely many outer systems involved in recursion. -/
namespace BiranII
open Module
noncomputable section
variable {K A V U ι : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [IsDomain A] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype ι]
  (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A)
  (T : Frame K A) (u : U) (n : ι → ℕ) (p : ι → K × K) (k : ℕ)

theorem choose_many (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z)) (hp : Function.Injective p)
    {γ : Type*} [Fintype γ] (W : γ → Submodule K V) :
    ∃ x : ι → U, ∀ j,
      (finrank K (W j ⊓ fatAtMany ev C n x : Submodule K V) : ℤ) ≤
        max ((finrank K (W j ⊓ fatAt ev C u k : Submodule K V) : ℤ) + leftCharge n p k)
          ((finrank K (W j ⊓ fatAt ev C u (k+1) : Submodule K V) : ℤ) + planeDim n p k) := by
  let _ : Nonempty U := ⟨u⟩
  have g := fun j => single_defect ev (C.comp (W j).subtype) T u n p k sep ht hp
  obtain ⟨_,⟨x,hx⟩,h⟩ := finite_locus ev sep _ g Finset.univ
  refine ⟨x,fun j => ?_⟩
  have e := (h x hx j (Finset.mem_univ _)).2
  rw [restrict_many,restrict_fat,restrict_fat] at e
  exact e

end
end BiranII
