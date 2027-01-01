import BiranIINativeTwoArmLineData
import BiranIINativeTwoArmPrincipalPreimage
import BiranIINativeSubopenFrameIso

/-! The literal principal two-arm preimage and its affine overlap
retain all three actual frames along the specified original module
iso. This exports the geometric data already used internally in
principal quotient lifting, for true higher cohomology via affine
acyclicity and Mayer-Vietoris. No new base point or chart is chosen. -/
namespace BiranII.NativeTwoArmPrincipalFramedCover
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
open BiranII.NativeTwoArmLineData BiranII.NativeTwoArmLineIso
open BiranII.NativeTwoArmPrincipalPreimage BiranII.NativeSubopenFrameIso
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_two_arm_principal_framed_cover_on_same_iso
    {X Y : Scheme.{u}} (p : X ⟶ Y) (D : Y.Opens) (s : Γ(Y,D))
    (M N : X.Modules) (e : M ≅ N) (P : NativeTwoArmLineData N)
    (hCov : P.U ⊔ P.V = p ⁻¹ᵁ D) :
    let W := P.U ⊓ P.V
    let hu : P.U ≤ p ⁻¹ᵁ D := (show P.U ≤ P.U ⊔ P.V from le_sup_left).trans hCov.le
    let hv : P.V ≤ p ⁻¹ᵁ D := (show P.V ≤ P.U ⊔ P.V from le_sup_right).trans hCov.le
    let a := p.appLE D P.U hu s
    let b := p.appLE D P.V hv s
    let c := p.appLE D W (inf_le_left.trans hu) s
    let U' := X.basicOpen a
    let V' := X.basicOpen b
    let W' := X.basicOpen c
    U' ⊔ V' = p ⁻¹ᵁ Y.basicOpen s ∧ W' = U' ⊓ V' ∧
      IsAffineOpen U' ∧ IsAffineOpen V' ∧ IsAffineOpen W' ∧
      Nonempty (SheafOfModules.unit U'.toScheme.ringCatSheaf ≅ M.restrict U'.ι) ∧
      Nonempty (SheafOfModules.unit V'.toScheme.ringCatSheaf ≅ M.restrict V'.ι) ∧
      Nonempty (SheafOfModules.unit W'.toScheme.ringCatSheaf ≅ M.restrict W'.ι) := by
  intro W hu hv a b c U' V' W'
  have hG := actual_native_two_arm_principal_preimage p D s P.U P.V hu hv hCov
  let eU := native_frame_from_module_iso e P.U P.eU
  let eV := native_frame_from_module_iso e P.V P.eV
  let eW := native_restricted_frame_iso M P.U eU W inf_le_left
  exact ⟨hG.1,hG.2.1,P.affU.basicOpen a,P.affV.basicOpen b,P.affW.basicOpen c,
    ⟨native_restricted_frame_iso M P.U eU U' (X.basicOpen_le a)⟩,
    ⟨native_restricted_frame_iso M P.V eV V' (X.basicOpen_le b)⟩,
    ⟨native_restricted_frame_iso M W eW W' (X.basicOpen_le c)⟩⟩

end
end BiranII.NativeTwoArmPrincipalFramedCover
