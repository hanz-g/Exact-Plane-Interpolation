import EPIPaperISexticOriginalCobleOldSeparatorPlaneCoefficient
import EPIPaperISexticOriginalCobleCubicSquareActualPlaneSection
import EPIPaperISexticOriginalCobleCubicOldPlaneFrameRead

/-! In the actual old separator frame the native F and the same cubic
really are the original two polynomials mapped into the same Cut ring.
This supplies exact coefficient equality, not equality up to a unit. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIOneMarkedRees EPI.CobleReesSeparatorCut
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev I := OriginalCobleOldCoordinateCenter K
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev V (t : actualReesIndex (I K)) (s : Poly₂ K) := (originalCobleOldSeparatorAffineOpen K t s).val
private abbrev A (t : actualReesIndex (I K)) (s : Poly₂ K) := CommRingCat.of (Cut (I K) t s)
private abbrev a (t : actualReesIndex (I K)) (s : Poly₂ K) :=
  originalCobleOldActualSeparatorLeftArrow K t s ≫ originalCobleOldLeftEmbedding K

private theorem appLE_top_eq_openImmersion_appIso {X Z : Scheme.{u}} (f : X ⟶ Z)
    [IsOpenImmersion f] (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ f ''ᵁ (⊤ : X.Opens)) :
    f.appLE (f ''ᵁ (⊤ : X.Opens)) ⊤ h = (f.appIso (⊤ : X.Opens)).hom := by
  apply (cancel_mono (f.appIso (⊤ : X.Opens)).inv).mp
  rw [Scheme.Hom.appLE_appIso_inv,Iso.hom_inv_id]
  let U := f ''ᵁ (⊤ : X.Opens)
  let j : U ⟶ U :=
    homOfLE ((f.image_mono h).trans
      (f.image_preimage_eq_opensRange_inf U ▸ inf_le_right))
  have hj : j = 𝟙 U := Subsingleton.elim _ _
  change Z.presheaf.map j.op = 𝟙 _
  rw [hj,op_id]
  exact Z.presheaf.map_id (op U)

private theorem appLE_top_isIso_of_open_range {X Z : Scheme.{u}} (f : X ⟶ Z)
    [IsOpenImmersion f] (U : Z.Opens) (hU : U = f ''ᵁ (⊤ : X.Opens))
    (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U) : IsIso (f.appLE U ⊤ h) := by
  subst U
  rw [appLE_top_eq_openImmersion_appIso f h]
  infer_instance

theorem original_coble_actual_separator_appLE_injective
    (t : actualReesIndex (I K)) (s : Poly₂ K)
    (h : (⊤ : (Spec (A K t s)).Opens) ≤ (a K t s) ⁻¹ᵁ V K t s) :
    Function.Injective ((a K t s).appLE (V K t s) ⊤ h) := by
  let b := originalCobleOldActualSeparatorLeftArrow K t s
  let j := originalCobleOldLeftEmbedding K
  let _ : IsOpenImmersion b := originalCobleOldActualSeparatorLeftArrow_openImmersion K t s
  let _ : IsOpenImmersion j := originalCobleOldLeftEmbedding_isOpenImmersion K
  have hR : V K t s = (a K t s) ''ᵁ ⊤ :=
    (originalCobleOldActualSeparatorLeftArrow_range_on_glued_old K t s).symm.trans
      ((a K t s).image_top_eq_opensRange).symm
  let _ : IsIso ((a K t s).appLE (V K t s) ⊤ h) :=
    appLE_top_isIso_of_open_range (a K t s) (V K t s) hR h
  exact (ConcreteCategory.bijective_of_isIso _).injective

theorem original_coble_cubic_and_F_actual_separator_coefficient
    (p : planeGrade K 3) (t : actualReesIndex (I K)) (s : Poly₂ K)
    (hU : V K t s ≤ (π K) ⁻¹ᵁ originalCobleCubicSquarePlaneOpen K 0)
    (ha : (⊤ : (Spec (A K t s)).Opens) ≤ (a K t s) ⁻¹ᵁ V K t s) :
    let r := (a K t s).appLE (V K t s) ⊤ ha
    let c := coefficient (I K) t s
    let e := (Scheme.ΓSpecIso (A K t s)).inv.hom
    r ((π K).appLE (originalCobleCubicSquarePlaneOpen K 0) (V K t s) hU
      (originalCoblePlaneHomogeneousChartCoefficient K 3 p 0)) =
        e (c (originalCobleCubicOnOldAffinePlane K p)) ∧
    r ((π K).appLE (originalCobleCubicSquarePlaneOpen K 0) (V K t s) hU
      (originalCoblePlaneHomogeneousChartCoefficient K 6 (originalCobleSexticDegreeSixNumerator K) 0)) =
        e (c (literalOriginalY0Equation K)) := by
  let r := (a K t s).appLE (V K t s) ⊤ ha
  let c := coefficient (I K) t s
  let e := (Scheme.ΓSpecIso (A K t s)).inv.hom
  have h₁ := original_coble_same_separator_native_plane_coefficient K t s
    (originalCobleCubicPlaneNumerator K p) hU ha
  have h₂ := original_coble_same_separator_native_plane_coefficient K t s
    (originalCoblePlaneChartSextic K 0) hU ha
  exact ⟨h₁,h₂.trans (congrArg (fun f : Poly₂ K => e (c f))
    (originalCoblePlaneChartSextic_dehomogenize K))⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
