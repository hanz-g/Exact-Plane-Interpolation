import EPIActualAffineOpenSpecRingSpan
import EPIPaperISexticOriginalCobleDVRSecondActualEveryNativeRowAffineRead

/-! Transport the exact arbitrary native row product to the actual
ambient affine open in the original second Rees. Both actual frame
equations and the coefficient restriction use the same Spec read.
No new copy of the chart and no abstract principal coordinates. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite BiranII Scheme.IdealSheafData
open EPIPaperI.CobleSecondBlowupChart EPI.ActualAffineOpenSpecRingRead
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev B (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  CommRingCat.of (actualReesChart (I K v U) t)
private abbrev a := originalCobleDVRSecondGlobalDegreeOneArrow K v
private abbrev J := (originalCobleDVRSecondGlobalWToSecond K v).ker
private abbrev D := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev V := originalCobleDVRSecondActualEveryNativeRowAffine K v
private abbrev E := originalCobleDVRSecondActualEveryNativeRowRead K v
private abbrev UGen := originalCobleDVRSecondActualEveryNativeRowExceptionalGenerator K v
private abbrev ZGen := originalCobleDVRSecondActualEveryNativeRowOldGenerator K v
private theorem regular_inverse_read {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (r : B) (hr : IsRegular r) : IsRegular (e.symm r) := by
  apply (Commute.isRegular_iff (fun x => mul_comm (e.symm r) x)).mpr
  intro x y h
  apply e.injective
  apply hr.left
  simpa only [map_mul,RingEquiv.apply_symm_apply] using congrArg e h

theorem original_actual_every_native_row_affine_equations
    (U : (F K v).affineOpens) (t tτ : actualReesIndex (I K v U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K v U) :
    (D K v).ideal (V K v U t)=Ideal.span (Set.singleton (ZGen K v U t tτ)) ∧
      (J K v).ideal (V K v U t)=Ideal.span (Set.singleton (UGen K v U t)) ∧
      IsRegular (ZGen K v U t tτ) ∧ IsRegular (UGen K v U t) ∧
      ZGen K v U t tτ * UGen K v U t=
        (Y K v).presheaf.map (V K v U t).val.leTop.op (originalCobleDVRSecondGlobalParameter K v) := by
  let e := E K v U t
  let b := a K v U t
  let _ : IsOpenImmersion b :=
    @IsOpenImmersion.comp _ _ _
      (ambientNativeChartArrow (I K v U) t) (originalCobleDVRSecondGlobalReesChart K v U)
      (nativeAmbientChart_isOpenImmersion (I K v U) t)
      (originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v U)
  let A := V K v U t
  let hTop : (⊤ : (Spec (B K v U t)).Opens)≤b⁻¹ᵁ A.val := b.preimage_opensRange.ge
  obtain ⟨hMul,hU,hZ⟩ := original_coble_actual_native_row_tau_regular_product K v U t tτ hτ
  refine ⟨actual_affine_open_ideal_span_from_native_Spec b A rfl hTop (D K v) _
    (original_coble_actual_old_ambient_ideal_on_every_native_row K v U t tτ hτ),
    actual_affine_open_ideal_span_from_native_Spec b A rfl hTop (J K v) _
      (originalCobleDVRSecondGlobalW_ideal_on_degreeOne K v U t),
    regular_inverse_read e _ hZ,regular_inverse_read e _ hU,?_⟩
  apply e.injective
  exact (map_mul e _ _).trans
    ((congrArg₂ (· * ·) (e.apply_symm_apply _) (e.apply_symm_apply _)).trans
      ((mul_comm _ _).trans (hMul.trans (original_actual_every_native_row_tau_read K v U t).symm)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
