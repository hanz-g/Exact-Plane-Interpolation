import EPIPaperISexticOriginalCobleDVRSecondPhysicalPrincipalContainments
import EPIPaperISexticOriginalCobleWNativePhysicalCellFrameRestriction
import EPIPaperISexticOriginalCobleDVRSecondWNativeTargetCrossAffineFrame
import EPIPaperISexticOriginalCobleDVRSecondWNativeSameAxisPhysicalTargetFrame

/-! The actual same-cell frame comparison on a genuine smaller
first-affine. All choices of raw ambient frames are cancelled by
normalization; the only remaining geometric condition is equality
of the original two native row classes modulo the square of the
same centre. No cell-frame equality is assumed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory BiranII AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ) (p : Cell.{u})
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev V (U : (F K v).affineOpens) (r : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U r).val
private abbrev H (U : (F K v).affineOpens) (r s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U r s
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev ρ {U V : (F K v).affineOpens} (h : V≤U) := (originalCobleDVRSecondAffineRestriction K v h).hom
private abbrev D := OriginalCobleWNativePhysicalCellFrameData K v p_z d p
private abbrev M := originalCobleDVRSecondExtendingAmbient K v d (d/6)
private abbrev E (A : D K v p_z d p) := originalCobleWNativePhysicalCellFrame K v p_z d p A
private abbrev Le {U V : (F K v).affineOpens} (h : V≤U)
    (r : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V)) (hs : ρ K v h r.val=s.val) :=
  original_Coble_DVR_second_global_principal_open_restriction_le K v h r s hs

set_option maxRecDepth 1600 in
theorem original_Coble_W_same_cell_frame_equality_on_common_native_affine
    (A₀ A₁ : D K v p_z d p) (U : (F K v).affineOpens)
    (h₀ : U≤A₀.affine) (h₁ : U≤A₁.affine)
    (r₀ r₁ : actualReesIndex (I K v U))
    (hr₀ : ρ K v h₀ A₀.index.val=r₀.val) (hr₁ : ρ K v h₁ A₁.index.val=r₁.val)
    (hD : IsDomain Γ(F K v,U.val)) (hRows : r₁.val-r₀.val∈(I K v U)^2)
    (T : (W K v).Opens) (hT₀ : T≤A₀.physical) (hT₁ : T≤A₁.physical)
    (l : T≤(f K v)⁻¹ᵁ H K v U r₀ r₁) :
    restrictNativeFrame (B K v d) (homOfLE hT₀) (E K v p_z d p A₀) =
      restrictNativeFrame (B K v d) (homOfLE hT₁) (E K v p_z d p A₁) := by
  let q := d/6
  let ht := original_Coble_second_native_overlap_le_left_principal K v U r₀ r₁
  let hs := original_Coble_second_native_overlap_le_right_principal K v U r₀ r₁
  let k₀ := l.trans ((f K v).preimage_mono ht)
  let k₁ := l.trans ((f K v).preimage_mono hs)
  let e₀ := restrictNativeFrame (M K v d) (homOfLE (Le K v h₀ A₀.index r₀ hr₀)) A₀.ambient
  let e₁ := restrictNativeFrame (M K v d) (homOfLE (Le K v h₁ A₁.index r₁ hr₁)) A₁.ambient
  let b₀ := originalCobleDVRSecondNativeExtendingProductSection K v U r₀ hD d q e₀
  let b₁ := originalCobleDVRSecondNativeExtendingProductSection K v U r₁ hD d q e₁
  let c := originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d q p.1.down T
    ((hT₀.trans A₀.inCell).trans inf_le_left)
  have hRes₀ := original_Coble_W_native_physical_cell_frame_restrict K v p_z d p A₀ T hT₀
  have hRes₁ := original_Coble_W_native_physical_cell_frame_restrict K v p_z d p A₁ T hT₁
  have hA₀ := original_Coble_W_native_target_physical_frame_cross_affine_restriction K v h₀ A₀.index r₀
    hr₀ d q A₀.ambient A₀.included b₀ T k₀ c
  have hA₁ := original_Coble_W_native_target_physical_frame_cross_affine_restriction K v h₁ A₁.index r₁
    hr₁ d q A₁.ambient A₁.included b₁ T k₁ c
  have he := original_Coble_W_native_same_axis_physical_target_frames_equal K v U r₀ r₁ d q ht hs
    e₀ e₁ b₀ b₁ hRows T l c
  exact hRes₀.trans (hA₀.symm.trans (he.symm.trans (hA₁.trans hRes₁.symm)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
