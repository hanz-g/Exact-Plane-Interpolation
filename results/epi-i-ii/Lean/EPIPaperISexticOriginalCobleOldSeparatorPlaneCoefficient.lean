import EPIPaperISexticOriginalCobleOldSeparatorPlaneProjection

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.SectionReadback
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRelativeGlue
open EPIOneMarkedRees EPI.CobleReesSeparatorCut
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev I := OriginalCobleOldCoordinateCenter K
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev πL := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
private abbrev O := originalOpen K
private abbrev W (t : actualReesIndex (I K)) (s : Poly₂ K) := (originalCobleOldSeparatorAffineOpen K t s).val
private abbrev A (t : actualReesIndex (I K)) (s : Poly₂ K) := CommRingCat.of (Cut (I K) t s)
private abbrev a (t : actualReesIndex (I K)) (s : Poly₂ K) :=
  originalCobleOldActualSeparatorLeftArrow K t s ≫ originalCobleOldLeftEmbedding K

private abbrev planeChartRing := EPIPaperI.ActualPlaneChartZero.chartRing K
private abbrev planeChartRead : CommRingCat.of (planeChartRing K) ⟶ Γ(originalPlane K,O K) :=
  Proj.awayToSection (EPIPaperI.ActualPlaneChartZero.grade K)
    (EPIPaperI.ActualPlaneChartZero.NativeScheme.planeX₀ K)

theorem original_coble_same_separator_native_plane_section_map
    (t : actualReesIndex (I K)) (s : Poly₂ K)
    (hV : W K t s ≤ (π K) ⁻¹ᵁ O K)
    (ha : (⊤ : (Spec (A K t s)).Opens) ≤ (a K t s) ⁻¹ᵁ W K t s) :
    (π K).appLE (O K) (W K t s) hV ≫ (a K t s).appLE (W K t s) ⊤ ha =
      (parameterization K).appLE (O K) ⊤ (top_le_preimage_originalOpen K) ≫
      (Spec.map (CommRingCat.ofHom (coefficient (I K) t s))).appTop := by
  let c : CommRingCat.of (Poly₂ K) ⟶ A K t s := CommRingCat.ofHom (coefficient (I K) t s)
  let f : Spec (A K t s) ⟶ affinePlane K := Spec.map c
  let q := parameterization K
  let k := a K t s
  let U := O K
  let V := W K t s
  let hq : (⊤ : (affinePlane K).Opens) ≤ q ⁻¹ᵁ U := top_le_preimage_originalOpen K
  let hf : (⊤ : (Spec (A K t s)).Opens) ≤ f ⁻¹ᵁ (⊤ : (affinePlane K).Opens) := le_rfl
  have h₁ := Scheme.Hom.appLE_comp_appLE k (π K) U V ⊤ hV ha
  have h₂ := Scheme.Hom.appLE_comp_appLE f q U ⊤ ⊤ hq hf
  have h₃ := Scheme.Hom.congr_appLE _
        (original_coble_same_separator_Spec_over_actual_plane K t s) U ⊤ (ha.trans (k.preimage_mono hV)) (hf.trans (f.preimage_mono hq))
  have h₄ : f.appLE ⊤ ⊤ hf = f.appTop := f.appLE_eq_app
  exact h₁.trans (h₃.trans (h₂.symm.trans (congrArg (fun m => q.appLE U ⊤ hq ≫ m) h₄)))

theorem original_coble_same_separator_native_plane_coefficient
    (t : actualReesIndex (I K)) (s : Poly₂ K) (d : planeChartRing K)
    (hV : W K t s ≤ (π K) ⁻¹ᵁ O K)
    (ha : (⊤ : (Spec (A K t s)).Opens) ≤ (a K t s) ⁻¹ᵁ W K t s) :
    (a K t s).appLE (W K t s) ⊤ ha
      ((π K).appLE (O K) (W K t s) hV ((planeChartRead K).hom d)) =
      (Scheme.ΓSpecIso (A K t s)).inv.hom (coefficient (I K) t s (dehomogenize K d)) := by
  let c : CommRingCat.of (Poly₂ K) ⟶ A K t s := CommRingCat.ofHom (coefficient (I K) t s)
  let f : Spec (A K t s) ⟶ affinePlane K := Spec.map c
  let D : Γ(originalPlane K,O K) := (planeChartRead K).hom d
  have hEq := original_coble_same_separator_native_plane_section_map K t s hV ha
  have hp : ((parameterization K).appLE (O K) ⊤ (top_le_preimage_originalOpen K)).hom D =
      (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom (dehomogenize K d) :=
    parameterization_appLE_awayToSection K d
  have hn : (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv ≫ f.appTop =
      c ≫ (Scheme.ΓSpecIso (A K t s)).inv := (Scheme.ΓSpecIso_inv_naturality c).symm
  exact (ConcreteCategory.congr_hom hEq D).trans
    ((congrArg f.appTop.hom hp).trans (ConcreteCategory.congr_hom hn (dehomogenize K d)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
