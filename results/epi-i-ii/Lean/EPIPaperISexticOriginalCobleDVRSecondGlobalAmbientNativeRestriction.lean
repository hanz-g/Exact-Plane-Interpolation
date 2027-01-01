import EPIPaperISexticOriginalCobleDVRSecondGlobalNativeGeneratorReadback
import EPIPaperISexticOriginalCobleDVRSecondNativeRestrictedIndex
import EPIPaperICobleSecondNativeReesChartRestriction

/-! On the actual first-family affine refinement, the same restricted
Rees index induces the literal global ambient principal-chart arrow.
Use the strict native graded chart square and the original colimit
transition, not an abstract replacement. -/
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
private abbrev a (U : (F K v).affineOpens) := originalCobleDVRSecondGlobalReesChart K v U
private abbrev n (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  ambientNativeChartArrow (I K v U) t
private abbrev b (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalDegreeOneArrow K v U t
private abbrev P (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
private abbrev S (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  CommRingCat.of (actualReesChart (I K v U) t)
private abbrev ρ {U V : (F K v).affineOpens} (h : V ≤ U) :=
  (originalCobleDVRSecondAffineRestriction K v h).hom
attribute [local instance] originalCobleDVRSecondGlobalReesChart_isOpenImmersion

instance original_Coble_DVR_second_global_degree_one_isOpenImmersion
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :
    IsOpenImmersion (originalCobleDVRSecondGlobalDegreeOneArrow K v U t) :=
  @IsOpenImmersion.comp _ _ _ (n K v U t) (a K v U)
    (nativeAmbientChart_isOpenImmersion (I K v U) t)
    (originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v U)

def originalCobleDVRSecondGlobalAmbientNativeRestrictionMap
    {U V : (F K v).affineOpens} (h : V ≤ U)
    (t : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V))
    (hs : ρ K v h t.val = s.val) : S K v U t ⟶ S K v V s :=
  CommRingCat.ofHom (nativeReesChartRestriction (ρ K v h) (I K v U) (I K v V)
    (originalCobleDVRSecondCentre_restriction_eq K v h).le t s hs)

theorem original_Coble_DVR_second_global_ambient_native_restriction_square
    {U V : (F K v).affineOpens} (h : V ≤ U)
    (t : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V))
    (hs : ρ K v h t.val = s.val) :
    b K v V s = Spec.map (originalCobleDVRSecondGlobalAmbientNativeRestrictionMap K v h t s hs) ≫
      b K v U t := by
  let f := originalCobleDVRSecondNativeAffineReesTransition K v h
  let c := Spec.map (originalCobleDVRSecondGlobalAmbientNativeRestrictionMap K v h t s hs)
  have hC : f ≫ a K v U = a K v V :=
    colimit.w (originalCobleDVRSecondGlobalReesData K v).functor (homOfLE h)
  have hN : n K v V s ≫ f = c ≫ n K v U t :=
    nativeReesChartRestriction_square (ρ K v h) (I K v U) (I K v V)
      (originalCobleDVRSecondCentre_restriction_eq K v h).le t s hs
      (originalCobleDVRSecondNativeAffineReesGradedMap_relevant K v h)
  exact (congrArg (fun z => n K v V s ≫ z) hC.symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ a K v U) hN).trans (Category.assoc _ _ _)))

theorem original_Coble_DVR_second_global_principal_open_is_native_range
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :
    P K v U t = (b K v U t).opensRange := by
  change a K v U ''ᵁ (n K v U t ''ᵁ ⊤) = (b K v U t).opensRange
  exact (congrArg (a K v U ''ᵁ ·) (Scheme.Hom.image_top_eq_opensRange (n K v U t))).trans
    (Scheme.Hom.opensRange_comp (n K v U t) (a K v U)).symm

theorem original_Coble_DVR_second_global_principal_open_restriction_le
    {U V : (F K v).affineOpens} (h : V ≤ U)
    (t : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V))
    (hs : ρ K v h t.val = s.val) : P K v V s ≤ P K v U t := by
  have hRange : (b K v V s).opensRange ≤ (b K v U t).opensRange := by
    intro x hx
    rcases hx with ⟨z,rfl⟩
    let c := Spec.map (originalCobleDVRSecondGlobalAmbientNativeRestrictionMap K v h t s hs)
    exact ⟨c z, (Scheme.Hom.comp_apply c (b K v U t) z).symm.trans
      (congrArg (fun f : Spec (S K v V s) ⟶ X K v => f z)
        (original_Coble_DVR_second_global_ambient_native_restriction_square K v h t s hs).symm)⟩
  exact (original_Coble_DVR_second_global_principal_open_is_native_range K v V s).le.trans
    (hRange.trans (original_Coble_DVR_second_global_principal_open_is_native_range K v U t).ge)

end EPIPaperISexticProj.E0AlgebraicSpecialization
