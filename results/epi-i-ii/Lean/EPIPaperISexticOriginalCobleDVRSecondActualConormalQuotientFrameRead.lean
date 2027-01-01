import EPIPaperISexticOriginalCobleDVRSecondActualNativeConormalClass
import EPIPaperISexticOriginalCobleDVRSecondActualConormalPairNativeLinearFrame

/-! The exact original affine centre quotient is identified with the
true Gamma structure ring by its actual closed immersion. Express the
native pulled class of any genuine linear row in the verified (tau,g)
basis over that exact structural ring. This supplies the necessary
unit/scalar input for balanced Euler coframes, not a new local model. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K v
private abbrev I := originalCobleDVRSecondCenter K v
private abbrev R (U : (Y K v).affineOpens) := Γ(Y K v,U.val)
private abbrev J (U : (Y K v).affineOpens) := (I K v).ideal U
private abbrev W (U : (Y K v).affineOpens) := (c K v) ⁻¹ᵁ U.val
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K v)).obj (I K v).sheaf
private abbrev ρ (U : (Y K v).affineOpens) : R K v U →+* Γ(G K,W K v U) :=
  ((c K v).app U.val).hom
variable (U : (Y K v).affineOpens)

private theorem ker_eq : J K v U=(ρ K v U).ker := by
  let _ : IsClosedImmersion (c K v) := originalCobleDVRSecondCenter_isClosedImmersion K v
  exact Scheme.Hom.ker_apply (c K v) U

private theorem surj : Function.Surjective (ρ K v U) := by
  let _ : IsClosedImmersion (c K v) := originalCobleDVRSecondCenter_isClosedImmersion K v
  exact (c K v).app_surjective U.val U.property

def originalCobleDVRSecondActualConormalQuotientStructureRingIso :
    (R K v U ⧸ J K v U) ≃+* Γ(G K,W K v U) :=
  (Ideal.quotEquivOfEq (ker_eq K v U)).trans ((ρ K v U).quotientKerEquivOfSurjective (surj K v U))

theorem original_Coble_DVR_second_actual_conormal_quotient_scalar_read
    (a : R K v U) :
    originalCobleDVRSecondActualConormalQuotientStructureRingIso K v U
      (Ideal.Quotient.mk (J K v U) a) = ρ K v U a := by
  simp only [originalCobleDVRSecondActualConormalQuotientStructureRingIso,
    RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,RingHom.quotientKerEquivOfSurjective_apply_mk]

variable (r : OriginalCobleDVRSecondCentralPairIndex K v)
private abbrev t : J K v r.U := ⟨r.tτ.val,r.tτ.property.1⟩
private abbrev g : J K v r.U := ⟨r.tg.val,r.tg.property.1⟩
private abbrev z := originalCobleDVRSecondActualNativeConormalClass K v
private abbrev e := originalCobleDVRSecondActualConormalPairNativeLinearFrame K v r
private abbrev q := Ideal.Quotient.mk (J K v r.U)
private abbrev σ := originalCobleDVRSecondActualConormalQuotientStructureRingIso K v r.U

theorem original_Coble_DVR_second_actual_conormal_native_row_frame_read
    (a b : R K v r.U) (x : J K v r.U)
    (hx : x.val=a*r.tτ.val+b*r.tg.val) :
    z K v r.U x=e K v r (σ K v r (q K v r a),σ K v r (q K v r b)) := by
  let u := z K v r.U
  have hX : x=a • t K v r + b • g K v r := Subtype.ext hx
  have hA := original_Coble_DVR_second_actual_native_conormal_class_add K v r.U
    (a • t K v r) (b • g K v r)
  have hT := original_Coble_DVR_second_actual_native_conormal_class_smul K v r.U a (t K v r)
  have hG := original_Coble_DVR_second_actual_native_conormal_class_smul K v r.U b (g K v r)
  have hRead : u x =
      ρ K v r.U a • u (t K v r) + ρ K v r.U b • u (g K v r) :=
    (congrArg u hX).trans (hA.trans (congrArg₂ (·+·) hT hG))
  have ht : u (t K v r)=originalCobleDVRSecondActualConormalTauPulledSection K v r := rfl
  have hg : u (g K v r)=originalCobleDVRSecondActualConormalGPulledSection K v r := rfl
  have hs₁ := original_Coble_DVR_second_actual_conormal_quotient_scalar_read K v r.U a
  have hs₂ := original_Coble_DVR_second_actual_conormal_quotient_scalar_read K v r.U b
  have hE := original_Coble_DVR_second_actual_conormal_pair_native_linear_frame_read K v r
    (σ K v r (q K v r a)) (σ K v r (q K v r b))
  exact hRead.trans
    ((congrArg₂ (·+·) (congrArg₂ (· • ·) hs₁.symm ht)
      (congrArg₂ (· • ·) hs₂.symm hg)).trans hE.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
