import EPIActualAffineGlobalScalarRegularity

/-! Chart-to-global scalar regularity on the actual affine open cover
of a scheme. Only a per-chart exact scalar readback is needed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPI.ActualPrincipalSpecialization
universe u w
variable {X Y : Scheme.{u}}

private theorem appTop_restrict_eq_appLE (p : X ⟶ Y) (U : X.Opens) (a : Γ(Y,⊤)) :
    X.presheaf.map U.leTop.op (p.appTop a) = p.appLE ⊤ U le_top a := by
  have hTop : p.appLE ⊤ ⊤ le_top = p.appTop := p.appLE_eq_app
  have h : p.appTop ≫ X.presheaf.map U.leTop.op = p.appLE ⊤ U le_top :=
    (congrArg (fun g : Γ(Y,⊤) ⟶ Γ(X,⊤) => g ≫ X.presheaf.map U.leTop.op) hTop.symm).trans
      (p.appLE_map (le_top : (⊤ : X.Opens) ≤ p ⁻¹ᵁ ⊤) U.leTop.op)
  exact (CommRingCat.comp_apply p.appTop (X.presheaf.map U.leTop.op) a).symm.trans
    (ConcreteCategory.congr_hom h a)

/-- Regularity witnessed on actual affine charts gives regularity on
every open of the very same scheme, for the genuine pulled back scalar. -/
theorem isRegular_pulled_global_of_affine_open_cover
    (p : X ⟶ Y) (C : X.OpenCover.{w}) (hAff : ∀ i, IsAffine (C.X i))
    (a : Γ(Y,⊤)) (hChart : ∀ i, IsRegular ((C.f i ≫ p).appTop a))
    (U : X.Opens) : IsRegular (X.presheaf.map U.leTop.op (p.appTop a)) := by
  let c : Γ(X,U) := p.appLE ⊤ U le_top a
  have h0 : X.presheaf.map U.leTop.op (p.appTop a) = c :=
    appTop_restrict_eq_appLE p U a
  rw [h0]
  apply (Commute.isRegular_iff (fun r : Γ(X,U) => mul_comm c r)).mpr
  intro x y hxy
  refine X.IsSheaf.section_ext fun z hz => ?_
  obtain ⟨i,z',hz'⟩ := C.exists_eq z
  let j := C.f i
  let _ : IsOpenImmersion j := C.map_prop i
  let _ : IsAffine (C.X i) := hAff i
  let W := j ⁻¹ᵁ U
  let V := j ''ᵁ W
  have hVU : V ≤ U := Set.image_preimage_subset j U.carrier
  have hzW : z' ∈ W := by
    change j z' ∈ U
    exact hz'.symm ▸ hz
  have hzV : z ∈ V := ⟨z',hzW,hz'⟩
  refine ⟨V,hVU,hzV,?_⟩
  have hComp : p.appLE ⊤ U le_top ≫ j.app U = (j ≫ p).appLE ⊤ W le_top :=
    (congrArg (fun f => p.appLE ⊤ U le_top ≫ f) (j.app_eq_appLE (U := U))).trans
      (Scheme.Hom.appLE_comp_appLE j p ⊤ U W le_top le_rfl)
  have hEval : j.app U c = (j ≫ p).appLE ⊤ W le_top a :=
    ConcreteCategory.congr_hom hComp a
  have hRes : (C.X i).presheaf.map W.leTop.op ((j ≫ p).appTop a) =
      (j ≫ p).appLE ⊤ W le_top a :=
    appTop_restrict_eq_appLE (j ≫ p) W a
  have hReg : IsRegular (j.app U c) := (hEval.trans hRes.symm).symm ▸
    isRegular_restriction_of_affine_global ((j ≫ p).appTop a) (hChart i) W
  have hx : j.app U x = j.app U y := hReg.left (by
    simpa only [map_mul] using congrArg (j.app U) hxy)
  let E := j.appIso W
  have hE : j.app U ≫ E.inv = X.presheaf.map (homOfLE hVU).op := j.app_appIso_inv U
  have hx' := ConcreteCategory.congr_hom hE x
  have hy' := ConcreteCategory.congr_hom hE y
  exact hx'.symm.trans ((congrArg E.inv hx).trans hy')

end EPI.ActualPrincipalSpecialization
