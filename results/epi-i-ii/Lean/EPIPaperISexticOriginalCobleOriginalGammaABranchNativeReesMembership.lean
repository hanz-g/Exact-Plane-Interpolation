import EPIPaperISexticOriginalCobleOriginalGammaAOldReesOpenRatio
import EPIPaperISexticOriginalCobleActualAOrderedDualFst
import EPIPaperISexticOriginalCobleActualABranchRationalGerm

/-! A true branch of Γ lies in the actual old numerator Rees chart if
its native plane numerator has nonzero first jet. The test uses the
canonical conductor chart and the very original marked branch point. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] actual_old_Rees_glued_chart_isOpenImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev a := originalOrderedABranchParameter K
private abbrev E (j : ActualE0BranchIndex) :=
  originalCobleAChartDualEvaluation K (a K j) (originalOrderedABranchUnit K j)
private abbrev F := originalCobleAffineNormalizationFromPlane K

private theorem conductor_branch_value_zero (j : ActualE0BranchIndex) :
    (P K).eval (a K j) = 0 := by
  classical
  let f := fun i : ActualE0BranchIndex => Polynomial.X-Polynomial.C (a K i)
  have h : P K = f j * ∏ i ∈ Finset.univ.erase j, f i :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)).symm
  rw [h,Polynomial.eval_mul]
  simp only [f,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self,zero_mul]

omit [CharZero K] [IsAlgClosed K] in
private theorem field_dual_second_mul (z w : TrivSqZeroExt K K) :
    (z*w).snd = z.fst*w.snd+z.snd*w.fst := rfl

theorem originalCobleActualGammaA_branch_native_Rees_mem_of_firstJet
    (s t : actualReesIndex (OriginalCobleOldCoordinateCenter K))
    (hs : F K s.val = actualAChartXZPolynomial K (P K))
    (hn : F K s.val ≠ 0)
    (hp : (OriginalCobleOldCoordinateCenter K).map (F K) = Ideal.span (Set.singleton (F K s.val)))
    (j : ActualE0BranchIndex) (ht : (E K j (F K t.val)).snd ≠ 0) :
    (originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K)
        (originalCobleActualABranchPrime K j) ∈
      (originalCobleOldReesAffineToGlued K t).opensRange := by
  let e := E K j
  let q := originalCobleActualABranchPrime K j
  let b := originalCobleActualGammaA_oldReesRatio K s t hn hp
  let g := originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K
  let U := (originalCobleOldReesAffineToGlued K t).opensRange
  have hf₀ : (e (F K s.val)).fst = 0 :=
    (congrArg (fun z : SrcA K => (e z).fst) hs).trans
      ((congrArg (fun z : TrivSqZeroExt K K => z.fst)
        (originalCobleAChartDualEvaluation_polynomial_coefficients K (a K j)
          (originalOrderedABranchUnit K j) (P K))).trans (conductor_branch_value_zero K j))
  have hm : e (F K t.val) = e (F K s.val) * e b :=
    (congrArg (fun z : SrcA K => e z) (originalCobleActualGammaA_oldReesRatio_mul K s t hn hp).symm).trans
      (map_mul e.toRingHom _ _)
  have hR : (e b).fst = originalOrderedABranchRead K j b :=
    DFunLike.congr_fun (originalCobleAChartDualEvaluation_fst_orderedBranch K j) b
  have hb : originalOrderedABranchRead K j b ≠ 0 := by
    intro hz
    apply ht
    have hzero : (e b).fst = 0 := hR.trans hz
    exact (congrArg (fun z : TrivSqZeroExt K K => z.snd) hm).trans
      ((field_dual_second_mul K _ _).trans (by rw [hf₀,hzero,zero_mul,mul_zero,add_zero]))
  have hq : q ∈ PrimeSpectrum.basicOpen b :=
    (PrimeSpectrum.mem_basicOpen b q).mpr (fun hz => hb (RingHom.mem_ker.mp hz))
  have hpre : g ⁻¹ᵁ U = PrimeSpectrum.basicOpen b :=
    originalCobleActualGammaA_oldReesOpen_preimage K s t hn hp
  exact (Scheme.Hom.mem_preimage g).mp ((congrArg (fun V => q ∈ V) hpre).mpr hq)

end EPIPaperISexticProj.E0AlgebraicSpecialization
