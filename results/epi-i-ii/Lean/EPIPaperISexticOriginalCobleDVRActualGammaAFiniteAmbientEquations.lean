import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteCentralPair
import EPIPaperISexticOriginalCobleDVRActualGammaAFrameRadiusRegular
import EPIPaperISexticOriginalCobleDVRSecondActualOldAmbientPrincipalAtlas
import EPIPaperISexticOriginalCobleDVRSecondFirstExceptionalOnOld

/-! The chosen corrected original finite g arm is a real affine open
of the second total family. Its two actual weight equations are the
pullback of the very same canonical first radius and the native τ/g.
This does not choose new weighted generators and does not assert a
weighted order until the later local coefficient comparison. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart Scheme.IdealSheafData
open BiranII.SecondClosedFiberAffineIdealReadback EPI.ActualAffineOpenSpecRingRead
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev X := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev B (A : D K) (Q : Q₀ K A) := CommRingCat.of (actualReesChart (I K A) Q.s)
private abbrev r (A : D K) (Q : Q₀ K A) := originalCobleDVRActualGammaAFiniteCentralPair K A Q
private abbrev g (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K A) Q.s
private abbrev T (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K) (r K A Q)
private abbrev π := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev M := originalCobleDVRFirstMarkedExceptionalIdeal K (v K)
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev u₀ (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev φ (A : D K) (Q : Q₀ K A) : Γ(Y K,(U K A).val) ⟶ B K A Q :=
  CommRingCat.ofHom (algebraMap Γ(Y K,(U K A).val) (actualReesChart (I K A) Q.s))

private theorem actual_corrected_g_over_first (A : D K) (Q : Q₀ K A) :
    g K A Q≫π K=Spec.map (φ K A Q)≫(U K A).property.fromSpec := by
  let a := ambientNativeChartArrow (I K A) Q.s
  let h := originalCobleDVRSecondGlobalReesChart K (v K) (U K A)
  let b := reesProjToBaseSpec (I K A)
  let i := (U K A).property.fromSpec
  have hJ : h≫π K=b≫i :=
    (originalCobleDVRSecondGlobalReesChart_cartesian K (v K) (U K A)).w.symm.trans
      (originalCobleDVRSecondNativeAffineRees_over_first K (v K) (U K A))
  have hH : a≫b=Spec.map (φ K A Q) :=
    reesActualChart_awayι_projToBaseSpec (I K A) Q.s
  change (a≫h)≫π K=_
  exact (Category.assoc _ _ _).trans ((congrArg (a≫·) hJ).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (·≫i) hH)))

private theorem actual_principal_pullback_through_affine
    {Y X : Scheme.{u}} {B : CommRingCat.{u}}
    (M : Y.IdealSheafData) (U : Y.affineOpens) (π : X ⟶ Y)
    (g : Spec B ⟶ X) (f : Γ(Y,U.val) ⟶ B) (z : Γ(Y,U.val))
    (hU : M.ideal U=Ideal.span (Set.singleton z))
    (hπ : g≫π=Spec.map f≫U.property.fromSpec) :
    (M.comap π).comap g=
      ofIdealTop ((Ideal.span (Set.singleton (f.hom z))).map (Scheme.ΓSpecIso B).inv.hom) := by
  let e : B →+* Γ(Spec B,⊤) := (Scheme.ΓSpecIso B).inv.hom
  have hMap : (M.ideal U).map f.hom=Ideal.span (Set.singleton (f.hom z)) :=
    (congrArg (Ideal.map f.hom) hU).trans
      ((Ideal.map_span f.hom _).trans (congrArg Ideal.span Set.image_singleton))
  calc
    _ = M.comap (g≫π) := (comap_comp M _ _).symm
    _ = M.comap (Spec.map f≫U.property.fromSpec) := congrArg (fun a => M.comap a) hπ
    _ = ofIdealTop (((M.ideal U).map f.hom).map e) :=
      actual_affine_ideal_coeff_pullback M U.property f
    _ = _ := by
      have hMapΓ : ((M.ideal U).map f.hom).map e =
          (Ideal.span (Set.singleton (f.hom z))).map e :=
        congrArg (fun I : Ideal B => I.map e) hMap
      exact congrArg
        (fun I : Ideal Γ(Spec B,⊤) => (ofIdealTop I : (Spec B).IdealSheafData)) hMapΓ

theorem originalCobleDVRActualGammaACorrectedGAmbientRadius_native_ideal
    (A : D K) (Q : Q₀ K A) :
    (J K).comap (g K A Q) =
      ofIdealTop ((Ideal.span (Set.singleton ((φ K A Q).hom (u₀ K A)))).map
        (Scheme.ΓSpecIso (B K A Q)).inv.hom) := by
  exact actual_principal_pullback_through_affine (M K) (U K A) (π K) (g K A Q)
    (φ K A Q) (u₀ K A) (originalCobleDVRActualGammaAFrameRadius_generates K A)
      (actual_corrected_g_over_first K A Q)

local instance originalCobleDVRActualGammaACorrectedGAmbientEquations_open (A : D K) (Q : Q₀ K A) : IsOpenImmersion (g K A Q) :=
  originalCobleDVRSecondAmbientPairChart_isOpenImmersion K (v K) (Sum.inr (r K A Q,true))

theorem originalCobleDVRActualGammaACorrectedGAmbient_actual_equations
    (A : D K) (Q : Q₀ K A) :
    ∃ u w : Γ(X K,(T K A Q).val),
      (J K).ideal (T K A Q)=Ideal.span (Set.singleton u) ∧
      (originalCobleDVRSecondActualOldAmbientIdeal K (v K)).ideal (T K A Q)=Ideal.span (Set.singleton w) ∧
      IsRegular w ∧
      ∀ h : (⊤ : (Spec (B K A Q)).Opens)≤(g K A Q)⁻¹ᵁ (T K A Q).val,
        (Scheme.ΓSpecIso (B K A Q)).hom ((g K A Q).appLE (T K A Q).val ⊤ h u)=(φ K A Q).hom (u₀ K A) ∧
        (Scheme.ΓSpecIso (B K A Q)).hom ((g K A Q).appLE (T K A Q).val ⊤ h w)=
          reesChartRatio (I K A) Q.s Q.t := by
  let hU : (g K A Q).opensRange=(T K A Q).val := rfl
  let hTop : (⊤ : (Spec (B K A Q)).Opens)≤(g K A Q)⁻¹ᵁ (T K A Q).val :=
    (g K A Q).preimage_opensRange.ge
  let e := actualAffineOpenSpecRead (g K A Q) (T K A Q).val hU hTop
  let z := (φ K A Q).hom (u₀ K A)
  let u := e.symm z
  obtain ⟨w,hReg,hW,hRead⟩ := original_coble_actual_old_ambient_g_pair_regular_equation K (v K) (r K A Q)
  refine ⟨u,w,?_,hW,hReg,?_⟩
  · exact actual_affine_open_ideal_span_from_native_Spec (g K A Q) (T K A Q) hU hTop (J K) z
      (originalCobleDVRActualGammaACorrectedGAmbientRadius_native_ideal K A Q)
  · intro h
    exact ⟨(actual_affine_open_Spec_read_apply (g K A Q) (T K A Q).val hU h u).symm.trans
      (e.apply_symm_apply z),hRead h⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
