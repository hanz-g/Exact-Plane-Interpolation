import EPIPaperISexticOriginalCobleWNativePhysicalCellFrameData
import EPIPaperISexticOriginalCobleDVRSecondWCommonPhysicalPrincipalRefinement
import EPIPaperISexticOriginalCobleDVRSecondNativeOverlapIsPhysicalIntersection

/-! Every point of two actual frame data admits a true smaller common
native affine, retaining both original row restrictions and the
actual physical W overlap. The whole smaller reduced centre can be
confined to the specified original Γ opening. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev q := originalCobleDVRSecondGlobalWToGamma K v
private abbrev j := originalCobleDVRSecondCenterInclusion K v
private abbrev H (U : (F K v).affineOpens) (r s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U r s
private abbrev ρ {U V : (F K v).affineOpens} (h : V≤U) := (originalCobleDVRSecondAffineRestriction K v h).hom
private abbrev D (p : Cell.{u}) := OriginalCobleWNativePhysicalCellFrameData K v p_z d p

structure OriginalCobleWPhysicalFramePointRefinement {p p' : Cell.{u}}
    (A₀ : D K v p_z d p) (A₁ : D K v p_z d p') (x : W K v) (O : (G K).Opens) where
  affine : (F K v).affineOpens
  le₀ : affine≤A₀.affine
  le₁ : affine≤A₁.affine
  point_mem : j K v (q K v x)∈affine.val
  centre_le : (j K v)⁻¹ᵁ affine.val≤O
  r₀ : actualReesIndex (I K v affine)
  r₁ : actualReesIndex (I K v affine)
  r₀_eq : ρ K v le₀ A₀.index.val=r₀.val
  r₁_eq : ρ K v le₁ A₁.index.val=r₁.val
  domain : IsDomain Γ(F K v,affine.val)
  physical : (W K v).Opens
  in₀ : physical≤A₀.physical
  in₁ : physical≤A₁.physical
  mem : x∈physical
  inOverlap : physical≤(f K v)⁻¹ᵁ H K v affine r₀ r₁

set_option maxRecDepth 1600 in
theorem original_Coble_W_native_point_refinement_from_actual_frames
    {p p' : Cell.{u}} (A₀ : D K v p_z d p) (A₁ : D K v p_z d p')
    (x : W K v) (hx : x∈A₀.physical⊓A₁.physical)
    (O : (G K).Opens) (hO : q K v x∈O) :
    Nonempty (OriginalCobleWPhysicalFramePointRefinement K v p_z d A₀ A₁ x O) := by
  have h₀ := A₀.inNative hx.1
  have h₁ := A₁.inNative hx.2
  obtain ⟨V,e₀,e₁,hV,hC,hs₀,hs₁⟩ :=
    original_Coble_W_common_physical_principal_refinement K v A₀.affine A₁.affine A₀.index A₁.index O x hO h₀ h₁
  let y := j K v (q K v x)
  let r₀ := originalCobleDVRSecondNativeRestrictedIndex K v e₀ y hV A₀.index
  let r₁ := originalCobleDVRSecondNativeRestrictedIndex K v e₁ y hV A₁.index
  let H₀ := (f K v)⁻¹ᵁ H K v V r₀ r₁
  let T := A₀.physical⊓A₁.physical⊓H₀
  have hH : x∈H₀ :=
    (congrArg (fun Z : (W K v).Opens => x∈Z)
      (original_Coble_W_native_overlap_eq_physical_intersection K v V r₀ r₁)).mpr ⟨hs₀,hs₁⟩
  exact ⟨⟨V,e₀,e₁,hV,hC,r₀,r₁,rfl,rfl,
    originalCobleDVRFirst_nonempty_affine_sections_domain K v V y hV,
    T,inf_le_left.trans inf_le_left,inf_le_left.trans inf_le_right,⟨hx,hH⟩,inf_le_right⟩⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
