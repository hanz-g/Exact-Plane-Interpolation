import EPI.MarkedPush
import EPICobleOldSeparatorExactRatioTransport
import EPI.PlaneBlowupNative

/-! Actual arbitrary finite ordered proper-center blowup: one separator
chosen in the original base plane gives the two genuine local Rees
charts at the selected original center. Their cut rings are the same
one-mark native charts after inverting the same base coefficient, and
both the original base map and the other-pivot ratio are read back. -/
namespace BiranII.OriginalMovingDirectionFiniteMarkedChart
open EPIOneMarkedRees EPI.Incidence.Coble.PlaneBlowup EPI.MarkedCenter
open EPIOneMarkedRees.Overlap.Fractions EPI.CobleReesSeparatorCut
open BiranII HomogeneousLocalization
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι]

private theorem center_map_on_actual_separator
    {S : Type u} [CommRing S] (p : ι → k × k) (hp : Function.Injective p)
    (j : ι) (s : R k) (f : R k →+* S)
    (hOther : ∀ a, a ≠ j → s ∈ markedIdeal (p a))
    (hs : IsUnit (f s)) :
    (center p).map f = (markedIdeal (p j)).map f := by
  rw [center_prod p hp]
  change (Ideal.mapHom f) (∏ a : ι, markedIdeal (p a)) = _
  rw [map_prod]
  refine Finset.prod_eq_single_of_mem j (Finset.mem_univ j) (fun a _ ha => ?_)
  exact (((markedIdeal (p a)).map f).eq_top_of_isUnit_mem
    (Ideal.mem_map_of_mem f (hOther a ha)) hs).trans Ideal.one_eq_top.symm

private theorem separator_value_ne
    (p : k × k) (s : R k) (h : IsCoprime (markedIdeal p) (Ideal.span {s})) :
    MvPolynomial.eval (markCoordinate p) s ≠ 0 := by
  intro hs
  obtain ⟨a,ha,b,hb,he⟩ := Ideal.isCoprime_iff_exists.mp h
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hb
  have hq := congrArg (MvPolynomial.eval (markCoordinate p)) he
  rw [map_add,EPI.MarkedCenter.eval_zero p ha,map_mul,hs,zero_mul,zero_add,map_one] at hq
  exact zero_ne_one hq

private abbrev originalOneMarkIndex (p : k × k) (i : Fin 2) :
    actualReesIndex (markedIdeal p) :=
  ⟨markedGenerator p i,markedGenerator_mem p i,(markedGenerator_prime p i).ne_zero⟩

private theorem original_one_mark_ratio_is_native_slope (p : k × k) (i : Fin 2) :
    reesChartRatio (markedIdeal p) (originalOneMarkIndex p i) (originalOneMarkIndex p i.rev) =
      EPI.Incidence.Coble.PlaneBlowup.slope p i := by
  unfold reesChartRatio EPI.Incidence.Coble.PlaneBlowup.slope
  simp only [Away.isLocalizationElem,pow_one]
  rfl

private abbrev nativeCutCoefficient (p : k × k) (i : Fin 2) (s : R k) :
    NativeChart p i →+* Localization.Away (nativeCoeff p i s) :=
  algebraMap (NativeChart p i) (Localization.Away (nativeCoeff p i s))

private theorem original_finite_separator_comparison
    (p : ι → k × k) (hp : Function.Injective p) (j : ι) :
    ∃ s : R k, s ≠ 0 ∧ MvPolynomial.eval (markCoordinate (p j)) s ≠ 0 ∧
      (∀ b : ι, b ≠ j → s ∈ markedIdeal (p b)) ∧
      ∃ a : Fin 2 → actualReesIndex (center p),
        (∀ i, (a i).val = s * markedGenerator (p j) i) ∧
        (∀ i : Fin 2, Comparison (center p) (markedIdeal (p j))
          (a i) (originalOneMarkIndex (p j) i) s) := by
  classical
  obtain ⟨s,hs,hKeep,hOther⟩ := EPI.MarkedCenter.separate p hp j
  have hmem (i : Fin 2) : s * markedGenerator (p j) i ∈ center p := by
    apply Ideal.mem_iInf.mpr
    intro b
    by_cases hb : b = j
    · rw [hb]
      exact Ideal.mul_mem_left _ _ (markedGenerator_mem _ _)
    · exact Ideal.mul_mem_right _ _ (hOther b hb)
  let a (i : Fin 2) : actualReesIndex (center p) :=
    ⟨s * markedGenerator (p j) i,hmem i,mul_ne_zero hs (markedGenerator_prime (p j) i).ne_zero⟩
  let g : R k →+* Localization.Away s := algebraMap (R k) (Localization.Away s)
  have hI : (center p).map g = (markedIdeal (p j)).map g :=
    center_map_on_actual_separator p hp j s g hOther
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s)
  refine ⟨s,hs,separator_value_ne (p j) s hKeep,hOther,a,fun _ => rfl,?_⟩
  intro i
  exact ⟨hs,rfl,hI⟩

private def originalNativeCutEquiv
    {I : Ideal (R k)} {a : actualReesIndex I} {s : R k}
    (p : k × k) (i : Fin 2)
    (H : Comparison I (markedIdeal p) a (originalOneMarkIndex p i) s) :
    Cut I a s ≃+* Localization.Away (nativeCoeff p i s) :=
  (compareEquiv H : Cut I a s ≃+* Cut (markedIdeal p) (originalOneMarkIndex p i) s)

private theorem originalNativeCutEquiv_coeff
    {I : Ideal (R k)} {a : actualReesIndex I} {s : R k}
    (p : k × k) (i : Fin 2)
    (H : Comparison I (markedIdeal p) a (originalOneMarkIndex p i) s)
    (f : R k) :
    originalNativeCutEquiv p i H (coefficient I a s f) =
      nativeCutCoefficient p i s (nativeCoeff p i f) :=
  compareEquiv_coeff H f

private theorem originalNativeCutEquiv_ratio
    {I : Ideal (R k)} {a : actualReesIndex I} {s : R k}
    (p : k × k) (i : Fin 2)
    (H : Comparison I (markedIdeal p) a (originalOneMarkIndex p i) s)
    (a' : actualReesIndex I) (h : a'.val = s * markedGenerator p i.rev) :
    originalNativeCutEquiv p i H (includeChart I a s (reesChartRatio I a a')) =
      nativeCutCoefficient p i s (EPI.Incidence.Coble.PlaneBlowup.slope p i) := by
  have hr := original_separator_compare_literal_ratio H a' (originalOneMarkIndex p i.rev) h
  have hSlope := congrArg (includeChart (markedIdeal p) (originalOneMarkIndex p i) s)
    (original_one_mark_ratio_is_native_slope p i)
  exact hr.trans hSlope

/-- Same actual chart and both indices after selecting the genuine
separator of the other proper centers, with nonzero value at the selected
center. No independently prescribed marking or chart isomorphism. -/
theorem actual_original_finite_ordered_marked_separator_charts_with_other_ideals
    (p : ι → k × k) (hp : Function.Injective p) (j : ι) :
    ∃ s : R k, s ≠ 0 ∧ MvPolynomial.eval (markCoordinate (p j)) s ≠ 0 ∧
      (∀ b : ι, b ≠ j → s ∈ markedIdeal (p b)) ∧
      ∃ (a : Fin 2 → actualReesIndex (center p))
        (e : ∀ i : Fin 2, Cut (center p) (a i) s ≃+*
          Localization.Away (nativeCoeff (p j) i s)),
        (∀ i, (a i).val = s * markedGenerator (p j) i) ∧
        (∀ (i : Fin 2) (f : R k), e i (coefficient (center p) (a i) s f) =
          nativeCutCoefficient (p j) i s (nativeCoeff (p j) i f)) ∧
        (∀ i : Fin 2, e i (includeChart (center p) (a i) s
          (reesChartRatio (center p) (a i) (a i.rev))) =
          nativeCutCoefficient (p j) i s (EPI.Incidence.Coble.PlaneBlowup.slope (p j) i)) := by
  obtain ⟨s,hs,hKeep,hOther,a,hGen,H⟩ := original_finite_separator_comparison p hp j
  let e (i : Fin 2) : Cut (center p) (a i) s ≃+*
      Localization.Away (nativeCoeff (p j) i s) := originalNativeCutEquiv (p j) i (H i)
  refine ⟨s,hs,hKeep,hOther,a,e,hGen,?_,?_⟩
  · intro i f
    exact originalNativeCutEquiv_coeff (p j) i (H i) f
  · intro i
    exact originalNativeCutEquiv_ratio (p j) i (H i) (a i.rev) (hGen i.rev)

/-- Original literal endpoint, obtained by forgetting only the extra separator membership. -/
theorem actual_original_finite_ordered_marked_separator_charts
    (p : ι → k × k) (hp : Function.Injective p) (j : ι) :
    ∃ s : R k, s ≠ 0 ∧ MvPolynomial.eval (markCoordinate (p j)) s ≠ 0 ∧
      ∃ (a : Fin 2 → actualReesIndex (center p))
        (e : ∀ i : Fin 2, Cut (center p) (a i) s ≃+*
          Localization.Away (nativeCoeff (p j) i s)),
        (∀ i, (a i).val = s * markedGenerator (p j) i) ∧
        (∀ (i : Fin 2) (f : R k), e i (coefficient (center p) (a i) s f) =
          nativeCutCoefficient (p j) i s (nativeCoeff (p j) i f)) ∧
        (∀ i : Fin 2, e i (includeChart (center p) (a i) s
          (reesChartRatio (center p) (a i) (a i.rev))) =
          nativeCutCoefficient (p j) i s (EPI.Incidence.Coble.PlaneBlowup.slope (p j) i)) := by
  obtain ⟨s,hs,hKeep,_hOther,a,e,hGen,hCoeff,hRatio⟩ :=
    actual_original_finite_ordered_marked_separator_charts_with_other_ideals p hp j
  exact ⟨s,hs,hKeep,a,e,hGen,hCoeff,hRatio⟩

end
end BiranII.OriginalMovingDirectionFiniteMarkedChart
