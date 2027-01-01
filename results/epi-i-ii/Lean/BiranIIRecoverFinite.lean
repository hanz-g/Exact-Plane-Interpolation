import BiranIIFatPoints
import BiranIIEtaleSection

/-! Recover finiteness of the full space from a single finite outer
    test. No convention that an infinite-dimensional space has size 0. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def exactSpace (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] (e : ℤ) : Prop :=
  FiniteDimensional K V ∧ (finrank K V : ℤ) = max e 0

theorem kernel_finite [FiniteDimensional K W] (C : V →ₗ[K] W)
    (h : FiniteDimensional K (ker C)) : FiniteDimensional K V := by
  obtain ⟨P,hP⟩ := (ker C).subtype.exists_leftInverse_of_injective (ker C).ker_subtype
  apply FiniteDimensional.of_injective (C.prod P)
  rw [← ker_eq_bot]
  apply eq_bot_iff.mpr
  intro x hx
  have e : (C x,P x) = (0,0) := mem_ker.mp hx
  let u : ker C := ⟨x, mem_ker.mpr (congrArg Prod.fst e)⟩
  have ep : P x = u := LinearMap.congr_fun hP u
  have hu : u = 0 := ep.symm.trans (congrArg Prod.snd e)
  rw [Submodule.mem_bot]
  exact congrArg Subtype.val hu

variable {A L U ι : Type*} [CharZero K] [CommRing A] [Algebra K A]
  [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [Field L] [Algebra K L] [Algebra A L] [IsFractionRing A L] [IsScalarTower K A L]
  [Fintype ι] [Nonempty ι] (ev : U → A →ₐ[K] K)
  (T : Frame K A) (ht : ∀ u, cotangentSpan T (ev u))
  (D : Submodule K L) (n : ι → ℕ) (x : ι → U)

omit [Fintype ι] in
include ht in
theorem chart_section_equiv :
    Nonempty (ker (chartJets T ev (oldSpace (A := A) D).subtype n x) ≃ₗ[K]
      upstairs ev D n x) := by
  rw [chart_ker_is_fat ev _ T (fun u => cotangent_euler _ _ (ht u)),
    ← reconcile_sections ev D T ht]
  let f := (fieldEmbedding K A L).comp (oldSpace (A := A) D).subtype
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (IsFractionRing.injective A L h)
  exact ⟨Submodule.equivMapOfInjective f hi _⟩

include ht in
theorem recover_finite (h : FiniteDimensional K (upstairs ev D n x)) :
    FiniteDimensional K (oldSpace (A := A) D) := by
  obtain ⟨f⟩ := chart_section_equiv ev T ht D n x
  exact kernel_finite _ (FiniteDimensional.of_injective f.toLinearMap f.injective)

omit [Fintype ι] in
include ht in
theorem retain_finite (h : FiniteDimensional K (oldSpace (A := A) D)) :
    FiniteDimensional K (upstairs ev D n x) := by
  obtain ⟨f⟩ := chart_section_equiv ev T ht D n x
  let _ := h
  exact Module.Finite.equiv f

end
end BiranII
