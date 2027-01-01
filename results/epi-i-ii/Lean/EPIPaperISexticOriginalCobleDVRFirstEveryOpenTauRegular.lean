import EPIPaperISexticOriginalCobleDVRFirstArmsTauRegular

/-! The true full first-family coefficient parameter is regular in
sections of each open of the glued first scheme. The verification is
local on its actual two-arm cover, not a reduced support equation. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u w

private theorem isRegular_of_actualCover_restriction {X : Scheme.{u}}
    (C : X.OpenCover.{w}) (U : X.Opens) (c : Γ(X,U))
    (hc : ∀ i, IsRegular ((C.f i).app U c)) : IsRegular c := by
  apply (Commute.isRegular_iff (fun r => mul_comm c r)).mpr
  intro a b hab
  refine X.IsSheaf.section_ext fun y hy => ?_
  obtain ⟨i,z,hz⟩ := C.exists_eq y
  let j := C.f i
  let _ : IsOpenImmersion j := C.map_prop i
  let W := j ⁻¹ᵁ U
  let V := j ''ᵁ W
  have hVU : V ≤ U := Set.image_preimage_subset j U.carrier
  have hzW : z ∈ W := by
    change j z ∈ U
    exact hz.symm ▸ hy
  have hyV : y ∈ V := ⟨z,hzW,hz⟩
  refine ⟨V, hVU, hyV, ?_⟩
  let E := j.appIso W
  have hE : j.app U ≫ E.inv = X.presheaf.map (homOfLE hVU).op :=
    j.app_appIso_inv U
  have hd : j.app U a = j.app U b := by
    apply (hc i).left
    simpa only [map_mul] using congrArg (j.app U) hab
  have h₁ : E.inv (j.app U a) = X.presheaf.map (homOfLE hVU).op a :=
    ConcreteCategory.congr_hom hE a
  have h₂ : E.inv (j.app U b) = X.presheaf.map (homOfLE hVU).op b :=
    ConcreteCategory.congr_hom hE b
  exact h₁.symm.trans ((congrArg E.inv hd).trans h₂)

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

theorem originalCobleDVRFirst_everyOpen_tau_regular
    (U : (originalCobleDVRFirstGlued K v).Opens) :
    IsRegular ((originalCobleDVRFirstCoefficientProjection K v).appLE ⊤ U le_top
      ((Scheme.ΓSpecIso (CommRingCat.of (PowerSeries K))).inv (PowerSeries.X : PowerSeries K))) := by
  let p := originalCobleDVRFirstCoefficientProjection K v
  let T := Spec (CommRingCat.of (PowerSeries K))
  let a : Γ(T, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries K))).inv PowerSeries.X
  let C := originalCobleDVRFirstTwoArmCover K v
  let c := p.appLE ⊤ U le_top a
  apply isRegular_of_actualCover_restriction C U c
  intro i
  let j := C.f i
  let V := j ⁻¹ᵁ U
  have he : p.appLE ⊤ U le_top ≫ j.app U = (j ≫ p).appLE ⊤ V le_top :=
    (congrArg (fun f => p.appLE ⊤ U le_top ≫ f) (j.app_eq_appLE (U := U))).trans
      (Scheme.Hom.appLE_comp_appLE j p ⊤ U V le_top le_rfl)
  have hl : IsRegular ((j ≫ p).appLE ⊤ V le_top a) := by
    change Bool at i
    cases i
    · exact originalCobleDVRFirstLeft_tau_regular K v _
    · exact originalCobleDVRFirstRight_tau_regular K v _
  have hd : j.app U c = (j ≫ p).appLE ⊤ V le_top a := ConcreteCategory.congr_hom he a
  exact hd.symm ▸ hl

end EPIPaperISexticProj.E0AlgebraicSpecialization
