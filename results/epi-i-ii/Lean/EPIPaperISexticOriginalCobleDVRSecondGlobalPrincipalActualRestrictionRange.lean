import EPIPaperISexticOriginalCobleDVRSecondGlobalAmbientNativeRestriction

/-! Equality, not just containment, of the true restricted degree-one
open with the original physical principal intersected with the inverse
image of the smaller first-family affine. This is a consequence of
Proj preimage for the literal mapped monomial and the actual gluing. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev π := originalCobleDVRSecondGlobalProjection K v
private abbrev a (U : (F K v).affineOpens) := originalCobleDVRSecondGlobalReesChart K v U
private abbrev n (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  ambientNativeChartArrow (I K v U) t
private abbrev P (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
private abbrev D (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  Proj.basicOpen (reesAlgebra.grade (I K v U)) (actualReesMonomial (I K v U) t)
private abbrev ρ {U V : (F K v).affineOpens} (h : V ≤ U) :=
  (originalCobleDVRSecondAffineRestriction K v h).hom
attribute [local instance] originalCobleDVRSecondGlobalReesChart_isOpenImmersion

private theorem principal_eq_image_native_basic
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :
    P K v U t = a K v U ''ᵁ D K v U t :=
  (original_Coble_DVR_second_global_principal_open_is_native_range K v U t).trans
    ((Scheme.Hom.opensRange_comp (n K v U t) (a K v U)).trans
      (congrArg (a K v U ''ᵁ ·) (nativeReesDegreeOneChart_opensRange (I K v U) t)))

theorem original_Coble_DVR_second_global_native_principal_range_restrict_eq
    {U V : (F K v).affineOpens} (h : V ≤ U)
    (t : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V))
    (hs : ρ K v h t.val = s.val) :
    P K v V s = ((π K v) ⁻¹ᵁ V.val) ⊓ P K v U t := by
  let T := originalCobleDVRSecondNativeAffineReesTransition K v h
  let G := originalCobleDVRSecondNativeAffineReesGradedMap K v h
  have hG : G (actualReesMonomial (I K v U) t) = actualReesMonomial (I K v V) s :=
    nativeReesSectionGradedMap_actualMonomial (ρ K v h) (I K v U) (I K v V)
      (originalCobleDVRSecondCentre_restriction_eq K v h).le t s hs
  have hD : T ⁻¹ᵁ D K v U t = D K v V s :=
    (Proj.map_preimage_basicOpen G (originalCobleDVRSecondNativeAffineReesGradedMap_relevant K v h)
      (actualReesMonomial (I K v U) t)).trans
      (congrArg (Proj.basicOpen (reesAlgebra.grade (I K v V))) hG)
  have hU : (a K v U) ⁻¹ᵁ P K v U t = D K v U t :=
    (congrArg (a K v U ⁻¹ᵁ ·) (principal_eq_image_native_basic K v U t)).trans
      ((a K v U).preimage_image_eq (D K v U t))
  have hT : T ≫ a K v U = a K v V :=
    colimit.w (originalCobleDVRSecondGlobalReesData K v).functor (homOfLE h)
  have hV : (a K v V) ⁻¹ᵁ P K v U t = D K v V s :=
    (congrArg (fun f : OriginalCobleDVRSecondNativeAffineRees K v V ⟶ X K v =>
      f ⁻¹ᵁ P K v U t) hT.symm).trans
      ((Scheme.Hom.comp_preimage T (a K v U) (P K v U t)).trans
        ((congrArg (T ⁻¹ᵁ ·) hU).trans hD))
  have hR : (a K v V).opensRange = (π K v) ⁻¹ᵁ V.val :=
    ((originalCobleDVRSecondGlobalReesData K v).toBase_preimage_eq_opensRange_ι V).symm.trans
      (congrArg (π K v ⁻¹ᵁ ·) (Scheme.Opens.opensRange_ι V.val))
  calc
    P K v V s = a K v V ''ᵁ D K v V s :=
      principal_eq_image_native_basic K v V s
    _ = a K v V ''ᵁ ((a K v V) ⁻¹ᵁ P K v U t) :=
      congrArg (a K v V ''ᵁ ·) hV.symm
    _ = (a K v V).opensRange ⊓ P K v U t :=
      (a K v V).image_preimage_eq_opensRange_inf _
    _ = _ := congrArg (· ⊓ P K v U t) hR

end EPIPaperISexticProj.E0AlgebraicSpecialization
