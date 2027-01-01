import BiranIINativeClosedIdealLineAffineExact

/-! Exact evaluation test at a genuine closed thickening contained in
one actual affine framed open. The global native closed adjunction
unit vanishes precisely when the actual frame coefficient of the
original section belongs to the actual ideal on that affine. The
support condition guarantees that restricting the closed evaluation
to this open loses no information. -/
namespace BiranII.NativeClosedSupportFramedCoefficientKernel
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativePullbackSections
open EPI.ActualOpenModuleFrame EPI.ActualNativePulledFrameUnit EPI.ActualPullbackOpenFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeSubopenFrameIso
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
theorem actual_closed_support_frame_coefficient_mem_iff
    {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) (U : X.affineOpens)
    (e : SheafOfModules.unit U.val.toScheme.ringCatSheaf ≅ M.restrict U.val.ι)
    (hSupp : (I.support : Set X) ⊆ (U.val : Set X))
    (s : Γ(M,⊤)) (r : Γ(X,U.val))
    (hCoeff : r • ambientCompatibleFrameSection M U.val e =
      M.presheaf.map U.val.leTop.op s) :
    actualNativePullSection I.subschemeι M ⊤ s = 0 ↔ r ∈ I.sections U.val := by
  let f := I.subschemeι
  let V := U.val
  let W := f ⁻¹ᵁ V
  let P := (Scheme.Modules.pullback f).obj M
  let v := ambientCompatibleFrameSection M V e
  let t := actualNativePullSection f M V v
  let j : V ⟶ (⊤ : X.Opens) := V.leTop
  let j' := (Opens.map f.base).map j
  have hW : W = ⊤ := by
    apply le_antisymm le_top
    intro x _
    apply (Scheme.Hom.mem_preimage f).mpr
    apply hSupp
    rw [← I.range_subschemeι]
    exact ⟨x,rfl⟩
  have hEq : f ⁻¹ᵁ V = f ⁻¹ᵁ (⊤ : X.Opens) := hW.trans f.preimage_top.symm
  have hj' : j' = eqToHom hEq := Subsingleton.elim _ _
  let _ : IsIso j' := by rw [hj']; infer_instance
  have hInj : Function.Injective (P.presheaf.map j'.op) :=
    (ConcreteCategory.bijective_of_isIso (P.presheaf.map j'.op)).1
  have hβ : actualNativePullSection f M V (M.presheaf.map j.op s) =
      P.presheaf.map j'.op (actualNativePullSection f M ⊤ s) :=
    actualNativePullSection_restrict f M j s
  have hLoc : actualNativePullSection f M V (M.presheaf.map j.op s) = (f.app V).hom r • t := by
    rw [← hCoeff]
    exact actualNativePullSection_mul f M V r v
  have hc : Function.Injective (fun a : Γ(I.subscheme,W) => a • t) := by
    have h := native_frame_top_bijective P W (pullbackOpenFrame f V M e)
    rw [actual_pullback_open_frame_ambient_section f V M e] at h
    exact h.injective
  have hker : (f.app V).hom r = 0 ↔ r ∈ I.sections V := by
    change r ∈ RingHom.ker (f.app V).hom ↔ _
    rw [I.ker_subschemeι_app U,I.sections_eq_ideal U]
  constructor
  · intro hs
    have hzero : (f.app V).hom r • t = (0 : Γ(I.subscheme,W)) • t := by
      rw [← hLoc,hβ,hs,map_zero,zero_smul]
    exact hker.mp (hc hzero)
  · intro hr
    apply hInj
    rw [← hβ,hLoc,hker.mpr hr,zero_smul,map_zero]
end
end BiranII.NativeClosedSupportFramedCoefficientKernel
