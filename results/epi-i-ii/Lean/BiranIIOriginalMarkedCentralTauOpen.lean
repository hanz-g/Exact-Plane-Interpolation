import BiranIIOriginalMarkedCentralOrigin

/-! The marked specialization on the physical closed τ-chart of the first
Rees Proj, and its original principal open. The homogeneous τ generator and
the scalar parameter τ are not identified. No global named attaching line is
introduced. -/
namespace BiranII.OriginalMarkedCentralTauOpen

open AlgebraicGeometry CategoryTheory MvPolynomial

set_option autoImplicit false

noncomputable section
universe u

section

variable {R : Type u} [CommRing R] [IsDomain R] (τ : R) (hτ : τ ≠ 0)

def tauParameterCut : Ideal (firstDNCActualTauChart τ hτ) :=
  Ideal.span {algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C τ)}

abbrev tauClosedRing := firstDNCActualTauChart τ hτ ⧸ tauParameterCut τ hτ

variable (q : Fin 2 → R)

def tauMarkedClosedEval :
    tauClosedRing τ hτ →+* (R ⧸ Ideal.span ({τ} : Set R)) := by
  let μ := Ideal.Quotient.mk (Ideal.span ({τ} : Set R))
  let e := μ.comp (firstDNCMarkedTauChartEval τ hτ q)
  have hz : e ((algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ)) (C τ)) = 0 := by
    change μ ((firstDNCMarkedTauChartEval τ hτ q)
      ((algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ)) (C τ))) = 0
    calc
      _ = μ τ := congrArg μ (firstDNCMarkedTauChartEval_coeff τ hτ q τ)
      _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  refine Ideal.Quotient.lift (tauParameterCut τ hτ) e ?_
  intro a ha
  change a ∈ Ideal.span
    {algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C τ)} at ha
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
  rw [hb, map_mul, hz, zero_mul]

theorem tau_marked_closed_eval_comp_mk :
    (tauMarkedClosedEval τ hτ q).comp (Ideal.Quotient.mk (tauParameterCut τ hτ)) =
      (Ideal.Quotient.mk (Ideal.span ({τ} : Set R))).comp
        (firstDNCMarkedTauChartEval τ hτ q) :=
  Ideal.Quotient.lift_comp_mk _ _ _

theorem tau_marked_closed_eval_ratio (j : Fin 2) :
    tauMarkedClosedEval τ hτ q
        (Ideal.Quotient.mk (tauParameterCut τ hτ) (firstDNCActualRatio τ hτ j)) =
      Ideal.Quotient.mk (Ideal.span ({τ} : Set R)) (q j) := by
  change ((tauMarkedClosedEval τ hτ q).comp (Ideal.Quotient.mk (tauParameterCut τ hτ)))
    (firstDNCActualRatio τ hτ j) = _
  rw [tau_marked_closed_eval_comp_mk]
  exact OriginalMarkedCentralOrigin.actual_marked_specialization_ratio τ q hτ j

theorem actual_marked_specialization_factors_through_closed_tau :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({τ} : Set R)))) ≫
        firstDNCMarkedSectionInFirstBlowup τ hτ q =
      (Spec.map (CommRingCat.ofHom (tauMarkedClosedEval τ hτ q)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (tauParameterCut τ hτ)))) ≫
      firstDNCActualTauChartι τ hτ := by
  let μ := Ideal.Quotient.mk (Ideal.span ({τ} : Set R))
  let e := firstDNCMarkedTauChartEval τ hτ q
  let l := tauMarkedClosedEval τ hτ q
  let k := Ideal.Quotient.mk (tauParameterCut τ hτ)
  let a := firstDNCActualTauChartι τ hτ
  have h₁ : Spec.map (CommRingCat.ofHom μ) ≫ Spec.map (CommRingCat.ofHom e) =
      Spec.map (CommRingCat.ofHom (μ.comp e)) :=
    (Spec.map_comp (CommRingCat.ofHom e) (CommRingCat.ofHom μ)).symm
  have h₂ : Spec.map (CommRingCat.ofHom l) ≫ Spec.map (CommRingCat.ofHom k) =
      Spec.map (CommRingCat.ofHom (μ.comp e)) :=
    (Spec.map_comp (CommRingCat.ofHom k) (CommRingCat.ofHom l)).symm.trans
      (congrArg
        (fun f : firstDNCActualTauChart τ hτ →+* (R ⧸ Ideal.span ({τ} : Set R)) =>
          Spec.map (CommRingCat.ofHom f)) (tau_marked_closed_eval_comp_mk τ hτ q))
  rw [firstDNCMarkedSection_factorsThroughTauChart, ← Category.assoc]
  exact congrArg (· ≫ a) (h₁.trans h₂.symm)

theorem actual_marked_specialization_mem_native_tau_open
    (z : (Spec (.of (R ⧸ Ideal.span ({τ} : Set R))) : Scheme.{u})) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({τ} : Set R)))) ≫
        firstDNCMarkedSectionInFirstBlowup τ hτ q) z ∈
      Proj.basicOpen (ReesG (firstDNCOriginalCenter τ))
        (actualReesMonomial (firstDNCOriginalCenter τ) (firstDNCTauIndex τ hτ)) := by
  rw [actual_marked_specialization_factors_through_closed_tau,
    ← firstDNCActualTauChartι_opensRange]
  exact ⟨_, rfl⟩

omit [IsDomain R] in
private theorem tau_self_ratio_eq_one :
    reesChartRatio (firstDNCOriginalCenter τ) (firstDNCTauIndex τ hτ)
      (firstDNCTauIndex τ hτ) = 1 := by
  let I := firstDNCOriginalCenter τ
  let t : actualReesIndex I := firstDNCTauIndex τ hτ
  let m := actualReesMonomial I t
  have hm : m ∈ ReesG I (1 : ℕ) :=
    reesAlgebra.monomialDegreeOne_mem_grade t.property.1
  change (HomogeneousLocalization.Away.isLocalizationElem hm hm :
    HomogeneousLocalization.Away (ReesG I) m) = 1
  apply HomogeneousLocalization.val_injective (Submonoid.powers m)
  rw [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.val_one]
  exact Localization.mk_self (⟨m ^ (1 : ℕ), ⟨1, rfl⟩⟩ : Submonoid.powers m)

end

theorem homogeneous_tau_line_equation_eq_one_on_closed_chart
    {R : Type u} [CommRing R] [_hR : IsDomain R] (τ : R) (hτ : τ ≠ 0) :
    Ideal.Quotient.mk (tauParameterCut τ hτ)
      (reesChartRatio (firstDNCOriginalCenter τ) (firstDNCTauIndex τ hτ)
        (firstDNCTauIndex τ hτ)) = 1 := by
  rw [tau_self_ratio_eq_one, map_one]

end
end BiranII.OriginalMarkedCentralTauOpen
