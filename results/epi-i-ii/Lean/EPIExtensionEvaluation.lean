import EPIExtensionRow
import EPIActualStructureVanishing
import TauCeti.AlgebraicGeometry.Cohomology.Flasque

/-! Given a twist carrying the quotient line to the unit, evaluate
the connecting map at the distinguished generator. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}} {A B M N : X.Modules}
variable {F : X.Modules ≌ X.Modules} (s : unitLine X ≅ F.functor.obj B)

def generator : Cohomology (F.functor.obj B) 0 :=
  (cohomologyZeroEquiv _).symm ((F.functor.obj B).unitHomEquivTop s.hom)

def read (a : B ⟶ M) : Cohomology (F.functor.obj M) 0 :=
  cohomologyMap (F.functor.map a) 0 (generator s)

theorem read_apply (a : B ⟶ M) :
    cohomologyZeroEquiv _ (read s a) =
      (F.functor.obj M).unitHomEquivTop (s.hom ≫ F.functor.map a) := by
  refine (cohomologyZeroEquiv_naturality (F.functor.map a) (generator s)).trans ?_
  refine Eq.trans ?_ (unitHomEquivTop_comp _ s.hom (F.functor.map a)).symm
  exact congrArg (fun x => (F.functor.map a).app ⊤ x)
    ((cohomologyZeroEquiv _).apply_symm_apply _)

theorem read_bijective : Function.Bijective (fun a : B ⟶ M => read s a) := by
  constructor
  · intro a b h
    apply F.functor.map_injective
    apply (cancel_epi s.hom).mp
    apply (F.functor.obj M).unitHomEquivTop.injective
    exact (read_apply s a).symm.trans ((congrArg (cohomologyZeroEquiv _) h).trans (read_apply s b))
  · intro x
    let f := (F.functor.obj M).unitHomEquivTop.symm (cohomologyZeroEquiv _ x)
    refine ⟨F.functor.preimage (s.inv ≫ f), (cohomologyZeroEquiv _).injective ?_⟩
    refine (read_apply s _).trans ?_
    refine Eq.trans ?_ ((F.functor.obj M).unitHomEquivTop.apply_symm_apply _)
    exact congrArg (F.functor.obj M).unitHomEquivTop
      ((congrArg (s.hom ≫ ·) (F.functor.map_preimage _)).trans (s.hom_inv_id_assoc f))

theorem read_comp (a : B ⟶ M) (f : M ⟶ N) :
    read s (a ≫ f) = cohomologyMap (F.functor.map f) 0 (read s a) := by
  change (cohomologyFunctor X 0).map (F.functor.map (a ≫ f)) (generator s) = _
  rw [Functor.map_comp,Functor.map_comp]
  rfl

theorem read_sub (a b : B ⟶ M) : read s (a-b) = read s a - read s b := by
  let _ : F.functor.Additive := F.functor.additive_of_preserves_binary_products
  change (cohomologyFunctor X 0).map (F.functor.map (a-b)) (generator s) = _
  rw [Functor.map_sub,Functor.map_sub]
  rfl

theorem read_id : read s (𝟙 B) = generator s := by
  unfold read
  rw [F.functor.map_id B,cohomologyMap_id]
  rfl

variable (R : ExtRow A B)

def boundary : Cohomology (F.functor.obj A) 1 :=
  cohomologyδ (R.short.map_of_exact F.functor) 0 1 rfl (generator s)

theorem boundary_zero_iff : R.boundary s = 0 ↔ ∃ r : B ⟶ R.E, r ≫ R.p = 𝟙 B := by
  unfold boundary
  rw [exact_cohomologyMap_cohomologyδ (R.short.map_of_exact F.functor) 0 1 rfl]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨r,rfl⟩ := (read_bijective (M := R.E) s).2 x
    exact ⟨r,(read_bijective s).1 ((read_comp s r R.p).trans (h.trans (read_id s).symm))⟩
  · rintro ⟨r,h⟩
    exact ⟨read s r,(read_comp s r R.p).symm.trans (by rw [h,read_id])⟩

end
end EPI.ExtRow
