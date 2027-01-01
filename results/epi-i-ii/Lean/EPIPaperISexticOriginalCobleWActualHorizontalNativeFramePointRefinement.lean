import EPIPaperISexticOriginalCobleWActualHorizontalNativePhysicalFrames
import EPIPaperISexticOriginalCobleWPhysicalFramePointRefinement
import EPIPaperISexticOriginalCobleWNativePhysicalCellFrameRestriction
import EPIPaperISexticOriginalCobleDVRSecondWNativeTargetCrossAffineFrame
import EPIPaperISexticOriginalCobleDVRSecondPhysicalPrincipalContainments

/-! Actual Z to X horizontal transition after the genuine
cross-first-affine refinement of two original physical cell frames.
The same actual named model unit is read on that physical refinement;
raw ambient choices cancel exactly as in the strict same-cell proof. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory BiranII
open AlgebraicGeometry.Scheme.Modules EPIPaperI.CobleSecondBlowupChart
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev M := originalCobleDVRSecondExtendingAmbient K v d (d/6)
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev e := originalCobleDVRSecondAxisNativeToBinary K v
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev D (p : Cell.{u}) := OriginalCobleWNativePhysicalCellFrameData K v p_z d p
private abbrev l₀ (a : Ax.{u}) : Cell.{u} := (ULift.up 1,a)
private abbrev l₁ (a : Ax.{u}) : Cell.{u} := (ULift.up 0,a)
private abbrev E (a : Ax.{u}) := C K v p_z (l₀ a)⊓C K v p_z (l₁ a)
private abbrev L {U V : (F K v).affineOpens} (h : V≤U)
    (r : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V))
    (hs : (originalCobleDVRSecondAffineRestriction K v h) r.val=s.val) :=
  original_Coble_DVR_second_global_principal_open_restriction_le K v h r s hs
private abbrev R {a : Ax.{u}} (A₀ : D K v p_z d (l₀ a)) (A₁ : D K v p_z d (l₁ a))
    (x : W K v) (G : (OriginalCobleActualStrictTransform K).Opens) :=
  OriginalCobleWPhysicalFramePointRefinement K v p_z d A₀ A₁ x G

set_option maxRecDepth 1600 in
theorem original_Coble_W_horizontal_actual_physical_frame_point_refinement
    (a : Ax.{u}) (A₀ : D K v p_z d (l₀ a)) (A₁ : D K v p_z d (l₁ a))
    (x : W K v) (G : (OriginalCobleActualStrictTransform K).Opens) (S : R K v p_z d A₀ A₁ x G)
    (B₀ : (Proj (grade K)).Opens) (hB : ⊤≤(e K v S.affine)⁻¹ᵁ B₀)
    (hZ : B₀≤Xo K 1) (hX : B₀≤Xo K 0) (y : Γ(F K v,S.affine.val))
    (hy : Ideal.Quotient.mk (I K v S.affine) y=originalCobleDVRSecondAxisNativePolyRead K v S.affine B₀ hB 1 hZ Polynomial.X)
    (hRows : S.r₁.val-y^2*S.r₀.val∈(I K v S.affine)^2) :
    let T := S.physical
    let hS : T≤E K v p_z a := le_inf (S.in₀.trans A₀.inCell) (S.in₁.trans A₁.inCell)
    let z := ((W K v).homOfLE hS).appTop
      (↑(originalCobleWNamedBidegreeModelHorizontalUnit K v p_z 1 0 a.down ^
        (6*(d : ℤ)-38*((d/6 : ℕ) : ℤ))) : Γ((E K v p_z a).toScheme,⊤))
    (restrictNativeFrame (B K v d) (homOfLE S.in₁)
      (originalCobleWNativePhysicalCellFrame K v p_z d (l₁ a) A₁)).hom =
      (O T.toScheme).globalSectionsSmul z≫
      (restrictNativeFrame (B K v d) (homOfLE S.in₀)
        (originalCobleWNativePhysicalCellFrame K v p_z d (l₀ a) A₀)).hom := by
  let q := d/6
  let U := S.affine
  let T := S.physical
  let hS : T≤E K v p_z a := le_inf (S.in₀.trans A₀.inCell) (S.in₁.trans A₁.inCell)
  let ht := original_Coble_second_native_overlap_le_left_principal K v U S.r₀ S.r₁
  let hs := original_Coble_second_native_overlap_le_right_principal K v U S.r₀ S.r₁
  let k₀ := S.inOverlap.trans ((f K v).preimage_mono ht)
  let k₁ := S.inOverlap.trans ((f K v).preimage_mono hs)
  let e₀ := restrictNativeFrame (M K v d) (homOfLE (L K v S.le₀ A₀.index S.r₀ S.r₀_eq)) A₀.ambient
  let e₁ := restrictNativeFrame (M K v d) (homOfLE (L K v S.le₁ A₁.index S.r₁ S.r₁_eq)) A₁.ambient
  let b₀ := originalCobleDVRSecondNativeExtendingProductSection K v U S.r₀ S.domain d q e₀
  let b₁ := originalCobleDVRSecondNativeExtendingProductSection K v U S.r₁ S.domain d q e₁
  let c₀ := originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d q 1 T
    ((S.in₀.trans A₀.inCell).trans inf_le_left)
  let c₁ := originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d q 0 T
    ((S.in₁.trans A₁.inCell).trans inf_le_left)
  have hRes₀ := original_Coble_W_native_physical_cell_frame_restrict K v p_z d (l₀ a) A₀ T S.in₀
  have hRes₁ := original_Coble_W_native_physical_cell_frame_restrict K v p_z d (l₁ a) A₁ T S.in₁
  have hA₀ := original_Coble_W_native_target_physical_frame_cross_affine_restriction K v S.le₀ A₀.index S.r₀
    S.r₀_eq d q A₀.ambient A₀.included b₀ T k₀ c₀
  have hA₁ := original_Coble_W_native_target_physical_frame_cross_affine_restriction K v S.le₁ A₁.index S.r₁
    S.r₁_eq d q A₁.ambient A₁.included b₁ T k₁ c₁
  have h := original_Coble_W_actual_horizontal_native_physical_frames_transition K v U S.r₀ S.r₁
    d q ht hs e₀ e₁ b₀ b₁ B₀ hB hZ hX y hy hRows p_z a.down T S.inOverlap hS
  exact (congrArg Iso.hom (hRes₁.trans hA₁.symm)).trans (h.trans
    (congrArg (fun m => (O T.toScheme).globalSectionsSmul
      (((W K v).homOfLE hS).appTop
        (↑(originalCobleWNamedBidegreeModelHorizontalUnit K v p_z 1 0 a.down ^
          (6*(d : ℤ)-38*(q : ℤ))) : Γ((E K v p_z a).toScheme,⊤)))≫m)
      (congrArg Iso.hom (hA₀.trans hRes₀.symm))))
end EPIPaperISexticProj.E0AlgebraicSpecialization
