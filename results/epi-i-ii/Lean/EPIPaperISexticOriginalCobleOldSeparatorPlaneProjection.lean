import EPIPaperISexticOriginalCobleOldActualSeparatorLeftArrow
import EPIPaperISexticOriginalCobleReesSexticCoordinateReadback

/-! Actual structural coefficient transport for an arbitrary original
plane chart fraction. The map ends in sections on the same selected
separator Spec, where both the F and C² readbacks must be compared. -/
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

theorem original_coble_same_separator_Spec_over_actual_plane
    (t : actualReesIndex (I K)) (s : Poly₂ K) :
    a K t s ≫ π K = Spec.map (CommRingCat.ofHom (coefficient (I K) t s)) ≫ parameterization K := by
  let b := originalCobleOldActualSeparatorLeftArrow K t s
  let j := originalCobleOldLeftEmbedding K
  have H : IsPullback (πL K) j (parameterization K) (π K) :=
    originalTwoOpen_left_cartesian (originalCobleOldRosterA K) (originalCobleOldRosterB K)
      (originalCobleOldCenterIdeal K) rfl
  calc
    (b ≫ j) ≫ π K = b ≫ (j ≫ π K) := Category.assoc _ _ _
    _ = b ≫ (πL K ≫ parameterization K) := congrArg (fun m => b ≫ m) H.w.symm
    _ = (b ≫ πL K) ≫ parameterization K := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun m => m ≫ parameterization K)
      (originalCobleOldActualSeparatorLeftArrow_over_affine K t s)

theorem original_coble_same_separator_principal_open_is_over_actual_plane_A
    (t : actualReesIndex (I K)) (s : Poly₂ K) :
    W K t s ≤ (π K) ⁻¹ᵁ O K := by
  let b := originalCobleOldActualSeparatorLeftArrow K t s
  let j := originalCobleOldLeftEmbedding K
  let _ : IsOpenImmersion b := originalCobleOldActualSeparatorLeftArrow_openImmersion K t s
  let _ : IsOpenImmersion j := originalCobleOldLeftEmbedding_isOpenImmersion K
  have hR : (a K t s).opensRange = W K t s :=
    originalCobleOldActualSeparatorLeftArrow_range_on_glued_old K t s
  intro x hx
  obtain ⟨z,hz⟩ := Scheme.Hom.mem_opensRange.mp (hR.symm ▸ hx)
  have ht : (Spec.map (CommRingCat.ofHom (coefficient (I K) t s))) z ∈
      (parameterization K) ⁻¹ᵁ originalOpen K :=
    (top_le_preimage_originalOpen K) (Opens.mem_top _)
  have hPt := congrArg (fun g : Spec (A K t s) ⟶ originalPlane K => g z)
    (original_coble_same_separator_Spec_over_actual_plane K t s)
  change (π K) x ∈ O K
  have hAt : (parameterization K) (Spec.map (CommRingCat.ofHom (coefficient (I K) t s)) z) ∈ O K := ht
  have hComp : (π K) ((a K t s) z) ∈ O K := hPt.symm ▸ hAt
  exact (congrArg (π K) hz) ▸ hComp

end EPIPaperISexticProj.E0AlgebraicSpecialization
