import EPIPaperISexticOriginalCobleCubicOldWholeFibreUnitOpen
import EPIPaperISexticOriginalCobleCubicSquareOldNativeCommonFrame
import EPIPaperISexticOriginalCobleGammaAOrderedContact
import EPIPaperISexticOriginalCobleCubicPairedBranchReadback

/-! The exact chosen original cubic coefficient evaluated on the
ordered normalized contact via the real old scheme equals its actual
original marked affine value. The native Spec K arrow and literal
dehomogenization are kept. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.SectionReadback
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark (pointEval affineSpecAt)
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev P := originalPlane K
private abbrev A := originalCobleCubicSquarePlaneOpen K 0
private abbrev π := originalCobleGluedOldProjection K
private abbrev μ (i : Fin 10) := originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i)
private abbrev z (b : Bool) (i : Fin 10) :=
  originalCobleGammaAOrderedContactToExceptional K (b,originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := pullback.fst (π K) (μ K i)
private abbrev y (b : Bool) (i : Fin 10) := z K b i ≫ p K i

theorem original_coble_actual_ordered_contact_cubic_coefficient
    (i : Fin 10) (b : Bool) (c : planeGrade K 3)
    (V : (Y K).Opens) (hV : V ≤ (π K) ⁻¹ᵁ A K)
    (hT : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ (y K b i) ⁻¹ᵁ V) :
    (Scheme.ΓSpecIso (CommRingCat.of K)).hom
      ((y K b i).appLE V ⊤ hT (originalCobleOldPulledCubicCoefficient K c 0 V hV)) =
      originalCobleCubicAtNode K (originalCobleFinTenOrder i) c.val := by
  let t := originalCoblePlaneHomogeneousChartCoefficient K 3 c 0
  let F := originalCobleCubicOnOldAffinePlane K c
  let m := originalCobleOldMarkedAffineFieldPoint K i
  let f := parameterization K
  let ρ := (pointEval (originalCobleOldRosterA K i) (originalCobleOldRosterB K i)).toRingHom
  let S := CommRingCat.of (Poly₂ K)
  let Q := CommRingCat.of K
  let h1 : (⊤ : (Spec Q).Opens) ≤ (y K b i ≫ π K) ⁻¹ᵁ A K :=
    hT.trans ((y K b i).preimage_mono hV)
  let h2 : (⊤ : (Spec Q).Opens) ≤ m ⁻¹ᵁ (⊤ : (Spec S).Opens) := le_top
  let h3 : (⊤ : (Spec Q).Opens) ≤ (m ≫ f) ⁻¹ᵁ A K :=
    h2.trans (m.preimage_mono (top_le_preimage_originalOpen K))
  have hY : y K b i ≫ π K = m ≫ f :=
    ((congrArg (· ≫ π K) (originalCobleGammaAOrderedContactToExceptional_over_old K
      (b,originalCobleFinTenOrder i))).trans
      (Category.assoc _ _ _)).trans
        ((originalCobleGammaAOrderedContact_over_original_plane K (b,originalCobleFinTenOrder i)).trans
          (originalCobleOldMarkedAffineFieldPoint_over_plane K i).symm)
  have hRead : f.appLE (A K) ⊤ (top_le_preimage_originalOpen K) t = (Scheme.ΓSpecIso S).inv F :=
    parameterization_appLE_awayToSection K (originalCobleCubicPlaneNumerator K c)
  have hM : m.appLE ⊤ ⊤ h2 = m.appTop := m.appLE_eq_app
  have hM' : (Scheme.ΓSpecIso Q).hom
      (m.appLE ⊤ ⊤ h2 ((Scheme.ΓSpecIso S).inv F)) = ρ F := by
    rw [hM]
    change (Scheme.ΓSpecIso Q).hom
      ((Spec.map (CommRingCat.ofHom ρ)).appTop ((Scheme.ΓSpecIso S).inv F)) = _
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ρ))
      ((Scheme.ΓSpecIso S).inv F)).trans
      (congrArg ρ ((Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv.apply_symm_apply F))
  calc
    _ = (Scheme.ΓSpecIso Q).hom ((y K b i ≫ π K).appLE (A K) ⊤ h1 t) :=
      congrArg (Scheme.ΓSpecIso Q).hom
        (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE (y K b i) (π K) (A K) V ⊤ hV hT) t)
    _ = (Scheme.ΓSpecIso Q).hom ((m ≫ f).appLE (A K) ⊤ h3 t) :=
      congrArg (Scheme.ΓSpecIso Q).hom (ConcreteCategory.congr_hom
        (Scheme.Hom.congr_appLE _ hY (A K) ⊤ h1 h3) t)
    _ = (Scheme.ΓSpecIso Q).hom (m.appLE ⊤ ⊤ h2 (f.appLE (A K) ⊤ (top_le_preimage_originalOpen K) t)) :=
      congrArg (Scheme.ΓSpecIso Q).hom
        (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE m f (A K) ⊤ ⊤
          (top_le_preimage_originalOpen K) h2) t).symm
    _ = ρ F := (congrArg (fun s => (Scheme.ΓSpecIso Q).hom (m.appLE ⊤ ⊤ h2 s)) hRead).trans hM'
    _ = _ := originalCobleCubicOldPlaneEvaluationAtSameMark K c (originalCobleFinTenOrder i)

end EPIPaperISexticProj.E0AlgebraicSpecialization
