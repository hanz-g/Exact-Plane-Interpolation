import EPIPaperICommonApplicationMarkedKernelGeneric

/-! Two sections of a separated morphism over a domain are equal if they agree over any injective extension. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open ActualSecondGeometry
universe u
attribute [local instance 2100] Field.toCommRing
variable {X Y S B : Scheme.{u}}

theorem equal_by_generic {R A : Type u} [CommRing R] [CommRing A]
    {φ : R →+* A} (h : Function.Injective φ)
    {π : Y ⟶ Spec (.of R)} [IsSeparated π]
    {s t : Spec (.of R) ⟶ Y} (hs : s ≫ π = 𝟙 _) (ht : t ≫ π = 𝟙 _)
    (e : Spec.map (CommRingCat.ofHom φ) ≫ s = Spec.map (CommRingCat.ofHom φ) ≫ t) :
    s = t := by
  have : IsClosedImmersion t := t.isClosedImmersion_of_comp_eq_id ht
  have a : t.ker ≤ s.ker := by
    rw [← marked_kernel_generic h s,← marked_kernel_generic h t,e]
  let l := IsClosedImmersion.lift t s a
  have c : l ≫ t = s := IsClosedImmersion.lift_fac _ _ _
  have f : l = 𝟙 _ := by
    calc
      l = l ≫ 𝟙 _ := (Category.comp_id l).symm
      _ = 𝟙 _ := by rw [← ht,← Category.assoc,c,hs,ht]
  rw [← c,f,Category.id_comp]

end
end EPI.Incidence.Coble.TwoWeights.Applications
