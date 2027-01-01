import EPIPaperISexticOriginalCobleOldGluedSeparatorAtlas

/-! Every point of the whole original left Rees fibre at the fixed mark
lies in one of its own two selected separator charts. This is a cover
of the exact same left marked pullback, not a two-chart model. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0 A743 TwoOpenRees
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark EPIOneMarkedRees
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev J := OriginalCobleOldCoordinateCenter K
private abbrev p (i : Fin 10) := originalCobleAffineOrderedMark K i
private abbrev a (i : Fin 10) := originalCobleOldRosterA K i
private abbrev b (i : Fin 10) := originalCobleOldRosterB K i
private abbrev L := OriginalCobleOldLeftReesArm K
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev πL := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
private abbrev mark (i : Fin 10) := affineSpecAt (a K i) (b K i)
private abbrev E (i : Fin 10) := pullback (πL K) (mark K i)
private abbrev ι (i : Fin 10) : E K i ⟶ Y K :=
  pullback.fst (πL K) (mark K i) ≫ originalCobleOldLeftEmbedding K

private theorem separator_nonzero_at_fixed_mark (i : Fin 10) (s : Poly₂ K)
    (hs : IsCoprime (markedIdeal (p K i)) (Ideal.span (Set.singleton s))) :
    (pointEval (a K i) (b K i)).toRingHom s ≠ 0 := by
  let f := (pointEval (a K i) (b K i)).toRingHom
  have hKer : f.ker = markedIdeal (p K i) := originalPointEval_ker_eq_markedIdeal _ _
  intro h
  have hsJ : s ∈ markedIdeal (p K i) := hKer ▸ RingHom.mem_ker.mpr h
  obtain ⟨c,hc,d,hd,hcd⟩ := Ideal.isCoprime_iff_exists.mp hs
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hd
  have hdJ : d ∈ markedIdeal (p K i) := by
    rw [hr,mul_comm]
    exact (markedIdeal (p K i)).mul_mem_left r hsJ
  have hOne : (1:Poly₂ K) ∈ markedIdeal (p K i) := hcd ▸ add_mem hc hdJ
  have hbad : f 1 = 0 := RingHom.mem_ker.mp (hKer.symm ▸ hOne)
  exact one_ne_zero ((map_one f).symm.trans hbad)

private theorem left_fibre_point_in_fixed_separator (i : Fin 10) (s : Poly₂ K)
    (hs : IsCoprime (markedIdeal (p K i)) (Ideal.span (Set.singleton s))) (x : E K i) :
    pullback.fst (πL K) (mark K i) x ∈ (πL K) ⁻¹ᵁ PrimeSpectrum.basicOpen s := by
  let l := pullback.fst (πL K) (mark K i)
  let r := pullback.snd (πL K) (mark K i)
  let e := (pointEval (a K i) (b K i)).toRingHom
  let y : PrimeSpectrum K := r x
  have H : πL K (l x) = mark K i (r x) := by
    calc
      _ = (l ≫ πL K) x := (Scheme.Hom.comp_apply l (πL K) x).symm
      _ = (r ≫ mark K i) x := congrArg (fun g : E K i ⟶ affinePlane K => g x) pullback.condition
      _ = _ := Scheme.Hom.comp_apply r (mark K i) x
  apply (Scheme.Hom.mem_preimage (πL K)).mpr
  rw [H]
  change s ∉ (PrimeSpectrum.comap e y).asIdeal
  change e s ∉ y.asIdeal
  intro h
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem y.asIdeal h
    (isUnit_iff_ne_zero.mpr (separator_nonzero_at_fixed_mark K i s hs)))

theorem originalCobleOldExceptionalLeftFibre_covered_by_its_two_separator_charts (i : Fin 10) :
    ∃ (s : Poly₂ K) (t : Fin 2 → actualReesIndex (J K)),
      s ≠ 0 ∧ IsCoprime (markedIdeal (p K i)) (Ideal.span (Set.singleton s)) ∧
      (∀ k : Fin 10, k ≠ i → s ∈ markedIdeal (p K k)) ∧
      (J K).map (algebraMap (Poly₂ K) (Localization.Away s)) =
        (markedIdeal (p K i)).map (algebraMap (Poly₂ K) (Localization.Away s)) ∧
      (∀ j, (t j).val = s*markedGenerator (p K i) j) ∧
      (⨆ j : Fin 2, (ι K i) ⁻¹ᵁ (originalCobleOldSeparatorAffineOpen K (t j) s).val) = ⊤ := by
  classical
  choose s hs hKeep hCut hI t ht hCover using originalCobleOldLeft_marked_separator_cover K
  refine ⟨s i,t i,hs i,hKeep i,hCut i,hI i,ht i,top_unique ?_⟩
  intro x _
  let y : L K := pullback.fst (πL K) (mark K i) x
  have hy := left_fibre_point_in_fixed_separator K i (s i) (hKeep i) x
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (hCover i hy)
  have hU := originalCobleOldLeftSeparator_maps_to_actual_affine K (t i j) (s i)
    (Opens.mem_inf.mpr ⟨hy,hj⟩)
  change originalCobleOldLeftEmbedding K y ∈ (originalCobleOldSeparatorAffineOpen K (t i j) (s i)).val at hU
  have hComp : (ι K i) x = originalCobleOldLeftEmbedding K y :=
    Scheme.Hom.comp_apply (pullback.fst (πL K) (mark K i)) (originalCobleOldLeftEmbedding K) x
  exact Opens.mem_iSup.mpr ⟨j,(Scheme.Hom.mem_preimage (ι K i)).mpr (hComp.symm ▸ hU)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
