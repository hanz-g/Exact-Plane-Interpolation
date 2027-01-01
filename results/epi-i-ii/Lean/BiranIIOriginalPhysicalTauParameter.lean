import BiranIIOriginalMarkedClosedTauImmersion

/-! The original physical closed τ-chart over the original parameter
residue, using the original degree-zero coefficient arrow.
The already constructed marked specialization is an actual section of
this structural map. No second blowup or affine-model isomorphism used. -/
namespace BiranII.OriginalPhysicalTauParameter

open AlgebraicGeometry CategoryTheory MvPolynomial
open BiranII.OriginalMarkedCentralTauOpen BiranII.OriginalMarkedClosedTauImmersion

set_option autoImplicit false

noncomputable section
universe u
variable {R : Type u} [CommRing R] (τ : R) (hτ : τ ≠ 0)

def originalActualTauParameterCoeff : R →+* firstDNCActualTauChart τ hτ :=
  (algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ)).comp C

def originalPhysicalTauResidueCoeff :
    (R ⧸ Ideal.span ({τ} : Set R)) →+* tauClosedRing τ hτ := by
  let k := Ideal.Quotient.mk (tauParameterCut τ hτ)
  let φ := originalActualTauParameterCoeff τ hτ
  have ht : (k.comp φ) τ = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change φ τ ∈ Ideal.span {φ τ}
    exact Ideal.subset_span (Set.mem_singleton _)
  refine Ideal.Quotient.lift (Ideal.span ({τ} : Set R)) (k.comp φ) ?_
  intro r hr
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hr
  rw [hb, map_mul, ht, zero_mul]

theorem original_physical_tau_residue_coeff_comp_mk :
    (originalPhysicalTauResidueCoeff τ hτ).comp
        (Ideal.Quotient.mk (Ideal.span ({τ} : Set R))) =
      (Ideal.Quotient.mk (tauParameterCut τ hτ)).comp
        (originalActualTauParameterCoeff τ hτ) :=
  Ideal.Quotient.lift_comp_mk _ _ _

theorem original_native_tau_chart_parameter_arrow :
    firstDNCActualTauChartι τ hτ ≫ firstDNCFirstBlowupToParameterSpec τ =
      Spec.map (CommRingCat.ofHom (originalActualTauParameterCoeff τ hτ)) := by
  let I := firstDNCOriginalCenter τ
  let φ : firstDNCPoly R →+* firstDNCActualTauChart τ hτ :=
    algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ)
  let c : R →+* firstDNCPoly R := C
  let j := firstDNCActualTauChartι τ hτ
  let p := reesProjToBaseSpec I
  let b := Spec.map (CommRingCat.ofHom c)
  have h : j ≫ p = Spec.map (CommRingCat.ofHom φ) :=
    reesActualChart_awayι_projToBaseSpec I (firstDNCTauIndex τ hτ)
  change j ≫ (p ≫ b) = Spec.map (CommRingCat.ofHom (φ.comp c))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ b) h).trans
      (Spec.map_comp (CommRingCat.ofHom c) (CommRingCat.ofHom φ)).symm)

theorem original_physical_tau_chart_parameter_square :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (tauParameterCut τ hτ))) ≫
          firstDNCActualTauChartι τ hτ) ≫ firstDNCFirstBlowupToParameterSpec τ =
      Spec.map (CommRingCat.ofHom (originalPhysicalTauResidueCoeff τ hτ)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({τ} : Set R)))) := by
  let k := Ideal.Quotient.mk (tauParameterCut τ hτ)
  let μ := Ideal.Quotient.mk (Ideal.span ({τ} : Set R))
  let φ := originalActualTauParameterCoeff τ hτ
  let β := originalPhysicalTauResidueCoeff τ hτ
  let a := Spec.map (CommRingCat.ofHom k)
  let j := firstDNCActualTauChartι τ hτ
  let p := firstDNCFirstBlowupToParameterSpec τ
  have hRing : β.comp μ = k.comp φ := original_physical_tau_residue_coeff_comp_mk τ hτ
  have hForward : a ≫ Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom (k.comp φ)) :=
    (Spec.map_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom k)).symm
  have hBackward : Spec.map (CommRingCat.ofHom β) ≫ Spec.map (CommRingCat.ofHom μ) =
      Spec.map (CommRingCat.ofHom (k.comp φ)) :=
    (Spec.map_comp (CommRingCat.ofHom μ) (CommRingCat.ofHom β)).symm.trans
      (congrArg (fun g : R →+* tauClosedRing τ hτ => Spec.map (CommRingCat.ofHom g)) hRing)
  exact (Category.assoc a j p).trans
    ((congrArg (a ≫ ·) (original_native_tau_chart_parameter_arrow τ hτ)).trans
      (hForward.trans hBackward.symm))

variable [IsDomain R] (q : Fin 2 → R)

theorem original_physical_tau_mark_section_ring :
    (tauMarkedClosedEval τ hτ q).comp (originalPhysicalTauResidueCoeff τ hτ) =
      RingHom.id (R ⧸ Ideal.span ({τ} : Set R)) := by
  let μ := Ideal.Quotient.mk (Ideal.span ({τ} : Set R))
  let e := tauMarkedClosedEval τ hτ q
  let β := originalPhysicalTauResidueCoeff τ hτ
  have hk : Function.Surjective μ := Ideal.Quotient.mk_surjective
  apply RingHom.ext
  intro a
  obtain ⟨r, rfl⟩ := hk a
  change e (β (μ r)) = μ r
  exact (congrArg e
    (RingHom.congr_fun (original_physical_tau_residue_coeff_comp_mk τ hτ) r)).trans
      (actual_closed_tau_mark_eval_coeff τ hτ q r)

theorem original_physical_tau_mark_section :
    Spec.map (CommRingCat.ofHom (tauMarkedClosedEval τ hτ q)) ≫
      Spec.map (CommRingCat.ofHom (originalPhysicalTauResidueCoeff τ hτ)) =
      𝟙 (Spec (.of (R ⧸ Ideal.span ({τ} : Set R)))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
    original_physical_tau_mark_section_ring, CommRingCat.ofHom_id, Spec.map_id]

end
end BiranII.OriginalPhysicalTauParameter
