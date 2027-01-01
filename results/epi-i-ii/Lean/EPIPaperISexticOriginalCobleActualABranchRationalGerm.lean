import EPIPaperISexticOriginalAOrderedDifferences

/-! Rational functions on the very original normalization chart, with
an extension to the stalk localization at the actual ordered branch.
A nonzero evaluation of the denominator is used, not arbitrary
membership in an unspecified regularity locus. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

/-- The actual A-chart's literal generic point reads the standard polynomial
in the same X/Z rational coordinate. -/
theorem originalCobleActualA_polynomial_rational (p : K[X]) :
    literalRatPointSource K (actualAChartXZPolynomial K p) =
      algebraMap K[X] (RatFunc K) p :=
  (RingHom.congr_fun (literalRatPointSource_comp_z K) (zPoly K p)).trans
    (DFunLike.congr_fun (ratZ_comp_zPoly K) p)

variable [CharZero K] [IsAlgClosed K]

/-- The exact prime defined by the old normalization's ordered branch value. -/
def originalCobleActualABranchPrime (j : ActualE0BranchIndex) : PrimeSpectrum (SrcA K) :=
  ⟨(originalOrderedABranchRead K j).toRingHom.ker,
    RingHom.ker_isPrime (originalOrderedABranchRead K j).toRingHom⟩

private theorem actualCobleABranchRational_unit (j : ActualE0BranchIndex)
    (d : (originalCobleActualABranchPrime K j).asIdeal.primeCompl) :
    IsUnit (literalRatPointSource K (d : SrcA K)) := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hd : (d : SrcA K) = 0 :=
    (literalRatPointSource_injective K) (hz.trans (map_zero (literalRatPointSource K)).symm)
  exact d.property (hd.symm ▸ (originalCobleActualABranchPrime K j).asIdeal.zero_mem)

def originalCobleActualABranchGermRational (j : ActualE0BranchIndex) :
    Localization.AtPrime (originalCobleActualABranchPrime K j).asIdeal →+* RatFunc K :=
  IsLocalization.lift
    (M := (originalCobleActualABranchPrime K j).asIdeal.primeCompl)
    (g := literalRatPointSource K) (actualCobleABranchRational_unit K j)

theorem originalCobleActualABranchGermRational_algebraMap
    (j : ActualE0BranchIndex) (x : SrcA K) :
    originalCobleActualABranchGermRational K j (algebraMap (SrcA K)
        (Localization.AtPrime (originalCobleActualABranchPrime K j).asIdeal) x) =
      literalRatPointSource K x :=
  IsLocalization.lift_eq
    (M := (originalCobleActualABranchPrime K j).asIdeal.primeCompl)
    (actualCobleABranchRational_unit K j) x

theorem originalCobleActualABranch_rational_fraction_regular
    (j : ActualE0BranchIndex) (p d : K[X])
    (hd : d.eval (originalOrderedABranchParameter K j) ≠ 0) :
    ∃ s : Localization.AtPrime (originalCobleActualABranchPrime K j).asIdeal,
      originalCobleActualABranchGermRational K j s =
        (algebraMap K[X] (RatFunc K) p) / (algebraMap K[X] (RatFunc K) d) := by
  let q := originalCobleActualABranchPrime K j
  let D := actualAChartXZPolynomial K d
  let P := actualAChartXZPolynomial K p
  let H := originalCobleActualABranchGermRational K j
  have hD : D ∈ q.asIdeal.primeCompl := by
    change ¬ originalOrderedABranchRead K j D = 0
    exact fun h => hd ((originalOrderedABranchRead_polynomial K j d).symm.trans h)
  let s : Localization.AtPrime q.asIdeal :=
    IsLocalization.mk' (Localization.AtPrime q.asIdeal) P ⟨D,hD⟩
  have hs : s * algebraMap (SrcA K) (Localization.AtPrime q.asIdeal) D =
      algebraMap (SrcA K) (Localization.AtPrime q.asIdeal) P :=
    IsLocalization.mk'_spec (Localization.AtPrime q.asIdeal) P
      (⟨D,hD⟩ : q.asIdeal.primeCompl)
  have eD := originalCobleActualABranchGermRational_algebraMap K j D
  have eP := originalCobleActualABranchGermRational_algebraMap K j P
  have heD : H (algebraMap (SrcA K) (Localization.AtPrime q.asIdeal) D) =
      algebraMap K[X] (RatFunc K) d :=
    eD.trans (originalCobleActualA_polynomial_rational K d)
  have heP : H (algebraMap (SrcA K) (Localization.AtPrime q.asIdeal) P) =
      algebraMap K[X] (RatFunc K) p :=
    eP.trans (originalCobleActualA_polynomial_rational K p)
  have hdn : d ≠ 0 := fun h =>
    hd ((congrArg (fun x : K[X] => x.eval (originalOrderedABranchParameter K j)) h).trans
      Polynomial.eval_zero)
  let f : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  have hfn : f d ≠ 0 := fun h => hdn ((RatFunc.algebraMap_injective K) (h.trans (map_zero f).symm))
  refine ⟨s,(eq_div_iff hfn).mpr ?_⟩
  exact (congrArg (fun x : RatFunc K => H s*x) heD.symm).trans
    ((map_mul H _ _).symm.trans ((congrArg (fun x : Localization.AtPrime q.asIdeal => H x) hs).trans
      heP))

end EPIPaperISexticProj.E0AlgebraicSpecialization
