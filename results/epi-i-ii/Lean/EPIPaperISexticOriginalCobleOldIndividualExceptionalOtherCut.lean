import EPIPaperISexticOriginalCobleOldIndividualExceptionalCutIdeal

/-! The same actual separator chart has unit ideal for each foreign labelled
whole old exceptional fibre. The proof uses its true projection to the
original affine plane and the actual separator vanishing at that label. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPI.CobleReesSeparatorCut EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0 A743 TwoOpenRees
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev I := OriginalCobleOldCoordinateCenter K
private abbrev π := originalCobleGluedOldProjection K
private abbrev πL := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
private abbrev mark (l : Fin 10) :=
  originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder l)

theorem original_coble_individual_exceptional_ideal_unit_on_other_cut
    (l : Fin 10) (t : actualReesIndex (I K)) (s : Poly₂ K)
    (hs : s ∈ markedIdeal (originalCobleAffineOrderedMark K l)) :
    (originalCobleOldIndividualExceptionalIdeal K l).comap
      (originalCobleOldActualSeparatorLeftArrow K t s ≫ originalCobleOldLeftEmbedding K) = ⊤ := by
  let C := CommRingCat.of (Cut (I K) t s)
  let p := pullback.fst (πL K) (originalCobleOldMarkedAffineFieldPoint K l)
  let z := pullback.snd (πL K) (originalCobleOldMarkedAffineFieldPoint K l)
  let d := pullback.fst (π K) (mark K l)
  let β := originalCobleOldLeftEmbedding K
  let f := originalCobleOldActualSeparatorLeftArrow K t s
  let e := originalCobleOldExceptionalLeftFibreIso K l
  let c : Poly₂ K →+* C := coefficient (I K) t s
  let r : Poly₂ K →+* K :=
    (pointEval (originalCobleOldRosterA K l) (originalCobleOldRosterB K l)).toRingHom
  let Cc : CommRingCat.of (Poly₂ K) ⟶ C := CommRingCat.ofHom c
  let Cr : CommRingCat.of (Poly₂ K) ⟶ CommRingCat.of K := CommRingCat.ofHom r
  let _ : IsOpenImmersion β := originalCobleOldLeftEmbedding_isOpenImmersion K
  let _ : IsClosedImmersion (mark K l) := by
    change IsClosedImmersion (originalY0MarkedFieldPoint K (originalCobleFinTenOrder l) ≫
      literalSexticOriginalQuotientToPlane K)
    let _ : IsClosedImmersion (originalY0MarkedFieldPoint K (originalCobleFinTenOrder l)) :=
      originalY0MarkedFieldPoint_isClosedImmersion K (originalCobleFinTenOrder l)
    let _ : IsClosedImmersion (literalSexticOriginalQuotientToPlane K) :=
      literalSexticOriginalQuotientToPlane_isClosedImmersion K
    infer_instance
  let _ : IsClosedImmersion d := inferInstanceAs (IsClosedImmersion (pullback.fst (π K) (mark K l)))
  have hDis : Disjoint (Set.range (f ≫ β)) (Set.range d) := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨y,hy⟩ ⟨w,hw⟩
    let w' := e.inv w
    have hOld : d w = β (p w') := by
      have he : e.hom w' = w := by
        change (e.inv ≫ e.hom) w = w
        rw [e.inv_hom_id]
        rfl
      exact (congrArg d he).symm.trans
        (congrArg (fun v : _ ⟶ OriginalCobleGluedOldArm K => v w')
          (originalCobleOldExceptionalLeftFibreIso_over_both K l).1)
    have hLeft : f y = p w' := β.isOpenEmbedding.injective (hy.trans (hw.symm.trans hOld))
    have hW : (Spec.map Cc) y = (Spec.map Cr) (z w') := by
      have h₁ : f ≫ πL K = Spec.map Cc :=
        originalCobleOldActualSeparatorLeftArrow_over_affine K t s
      have h₂ : p ≫ πL K = z ≫ Spec.map Cr :=
        pullback.condition (f := πL K) (g := originalCobleOldMarkedAffineFieldPoint K l)
      exact (congrArg (fun v : Spec C ⟶ Spec (CommRingCat.of (Poly₂ K)) => v y) h₁).symm.trans
        ((congrArg (πL K) hLeft).trans (congrArg (fun v => v w') h₂))
    have hrKer : RingHom.ker r = markedIdeal (originalCobleAffineOrderedMark K l) :=
      originalPointEval_ker_eq_markedIdeal _ _
    have hZero : r s = 0 := RingHom.mem_ker.mp (hrKer.symm ▸ hs)
    have hMember : s ∈ (PrimeSpectrum.comap r (show PrimeSpectrum K from z w')).asIdeal := by
      change r s ∈ (show PrimeSpectrum K from z w').asIdeal
      rw [hZero]
      exact Ideal.zero_mem _
    have hsC : c s ∈ (show PrimeSpectrum C from y).asIdeal := by
      have heq : PrimeSpectrum.comap c (show PrimeSpectrum C from y) =
          PrimeSpectrum.comap r (show PrimeSpectrum K from z w') := hW
      have h' : s ∈ (PrimeSpectrum.comap c (show PrimeSpectrum C from y)).asIdeal :=
        (congrArg (fun R : PrimeSpectrum (Poly₂ K) => s ∈ R.asIdeal) heq).mpr hMember
      exact h'
    let Q : PrimeSpectrum C := y
    exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q.asIdeal hsC (coefficient_unit (I K) t s))
  change d.ker.comap (f ≫ β) = ⊤
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion d (f ≫ β)]
  exact (Scheme.Hom.ker_eq_top_iff_isEmpty _).mpr (Scheme.isEmpty_pullback _ _ hDis)

end EPIPaperISexticProj.E0AlgebraicSpecialization
