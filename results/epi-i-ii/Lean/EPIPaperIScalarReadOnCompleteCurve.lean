import EPIPaperICommonApplicationSameNodesOnTotal

/-! A single field point detects the scalar value of every regular function on a proper integral component. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u

open Branch Lift
variable {X Y : Scheme.{u}} {U V : X.Opens} {T : X.Modules}
    {R : Type u} [CommRing R] (P : Spec (.of R) ⟶ X)
    (u : ⊤ ≤ P ⁻¹ᵁ U) (v : ⊤ ≤ P ⁻¹ᵁ V)

open EPI.Incidence.Coble.Copies (SpecOf)
variable {K : Type u} [Field K] [IsAlgClosed K] [X.Over (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))] (p : SpecOf K ⟶ X)
    (q : X ⟶ Y) (π : Y ⟶ Spec (.of (PowerSeries K)))
    {W : Y.Opens} (w : ⊤ ≤ q ⁻¹ᵁ W)



theorem point_detects_global : Function.Injective p.appTop := by
  have k := X.bijective_baseRingToGlobalSections_of_isAlgClosed_of_isReduced_of_connectedSpace K
  have t : Function.Injective (p.appTop.hom.comp (baseRingToGlobalSections K X)) :=
    (p.appTop.hom.comp (baseRingToGlobalSections K X)).injective
  intro x y h
  obtain ⟨x,rfl⟩ := k.2 x
  obtain ⟨y,rfl⟩ := k.2 y
  exact congrArg (baseRingToGlobalSections K X) (t h)

include w in
theorem constant_along (h : (p ≫ q) ≫ π =
    Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))) (s : Γ(Y,W)) :
    ∃ r : PowerSeries K, q.appLE W ⊤ w (s - openCoeff π W r) = 0 := by
  have e : ⊤ ≤ (p ≫ q) ⁻¹ᵁ W := by
    rw [Scheme.Hom.comp_preimage,top_unique w,Scheme.Hom.preimage_top]
  let r := PowerSeries.C (evalTrait (p ≫ q) e s)
  refine ⟨r,?_⟩
  apply point_detects_global p
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).hom).injective
  have v : p.appTop = p.appLE ⊤ ⊤ p.preimage_top.ge := (p.appLE_eq_app (U:=⊤)).symm
  rw [map_zero p.appTop.hom,map_zero (Scheme.ΓSpecIso _).hom.hom,v]
  change (Scheme.ΓSpecIso (.of K)).hom
    (atOpen p p.preimage_top.ge (atOpen q w (s - openCoeff π W r))) = 0
  rw [at_comp p q _ w e]
  change evalTrait (p ≫ q) e (s - openCoeff π W r) = 0
  rw [map_sub,trait_coeff _ e π _ h,PowerSeries.constantCoeff_C,sub_self]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
