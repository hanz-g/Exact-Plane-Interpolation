import EPIPaperISexticOriginalCobleDVREulerActualLaurentNumerator
import EPIPaperISexticOriginalCobleDVREulerOriginalBranchPoleCancellation
import EPIPaperISexticOriginalCobleActualABranchOtherPoles

/-! The normalized derivative from the one actual moving mark and the
single Čech rational representative have a difference regular at both
literal branches of that mark. This is germ regularity in the original
normalization A coordinate with the actual inclusion in K(y). -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev ι : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
private abbrev P := originalCobleEulerAllBranchPolynomial K

def originalCobleDVRActualNormalizedDirectionalRational
    (v : Fin 10 → K × K) (i : Fin 10) : RatFunc K :=
  literalRatPointSource K (originalCobleEulerActualLaurentNumerator K v i) / ι K ((P K)^2)

private theorem actualCoble_normalized_directional_repr
    (v : Fin 10 → K × K) (i : Fin 10) (p d : K[X]) (hd : d ≠ 0)
    (h : actualAChartXZPolynomial K p = originalCobleEulerActualLaurentNumerator K v i *
      actualAChartXZPolynomial K d) :
    ι K p / ι K (d*(P K)^2) = originalCobleDVRActualNormalizedDirectionalRational K v i := by
  let f := ι K
  let R := literalRatPointSource K
  let N := originalCobleEulerActualLaurentNumerator K v i
  have hn : f d ≠ 0 := fun e => hd ((RatFunc.algebraMap_injective K) (e.trans (map_zero f).symm))
  have hN : f p = R N * f d :=
    (originalCobleActualA_polynomial_rational K p).symm.trans
      ((congrArg (fun x : SrcA K => R x) h).trans ((map_mul R _ _).trans
        (congrArg (fun y : RatFunc K => R N*y) (originalCobleActualA_polynomial_rational K d))))
  calc
    _ = (R N * f d) / (f d * f ((P K)^2)) := congrArg₂ (· / ·) hN (map_mul f _ _)
    _ = (f d * R N) / (f d * f ((P K)^2)) :=
      congrArg (fun n : RatFunc K => n / (f d * f ((P K)^2))) (mul_comm _ _)
    _ = _ := mul_div_mul_left (R N) (f ((P K)^2)) hn

theorem originalCobleDVRActualNormalizedDirectional_minus_correction_regular
    (v : Fin 10 → K × K) (i : Fin 10) (b : Bool) :
    let j : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
    ∃ s : Localization.AtPrime (originalCobleActualABranchPrime K j).asIdeal,
      originalCobleActualABranchGermRational K j s =
        originalCobleDVRActualNormalizedDirectionalRational K v i -
          originalCobleActualABranchRationalCorrection K (originalCobleDVRActualEulerBranchValue K v) := by
  let j : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
  let a := originalOrderedABranchParameter K j
  let χ := originalCobleDVRActualEulerBranchValue K v
  let f := ι K
  obtain ⟨n,p,hp⟩ := originalCobleEulerActualLaurentNumerator_has_repr K v i
  let d : K[X] := Polynomial.X^n
  obtain ⟨hp₀,hd₀,hres⟩ :=
    originalCobleEulerActualLaurentNumerator_repr_at_branch K v i b n p hp
  have hdn : d ≠ 0 := fun h => hd₀
    ((congrArg (fun x : K[X] => x.eval a) h).trans Polynomial.eval_zero)
  have hrepr := actualCoble_normalized_directional_repr K v i p d hdn hp
  obtain ⟨P₁,D₁,hD₁,hfrac⟩ :=
    originalCobleEulerOriginalBranchPole_cancel K f (RatFunc.algebraMap_injective K) j p d hp₀ hd₀
  have hPole : f (Polynomial.C (p.derivative.eval a / (d.eval a * ((P K).derivative.eval a)^2))) /
      f (Polynomial.X-Polynomial.C a) = originalCobleActualABranchPole K χ j :=
    congrArg (fun z : K => f (Polynomial.C z) / f (Polynomial.X-Polynomial.C a)) hres
  have hfrac' : originalCobleDVRActualNormalizedDirectionalRational K v i -
      originalCobleActualABranchPole K χ j = f P₁ / f D₁ :=
    ((congrArg₂ (· - ·) hrepr hPole).symm.trans hfrac)
  obtain ⟨r,hr⟩ := originalCobleActualABranch_rational_fraction_regular K j P₁ D₁ hD₁
  obtain ⟨s,hs⟩ := originalCobleActualABranchRationalCorrection_others_regular K χ j
  let φ := originalCobleActualABranchGermRational K j
  refine ⟨r-s,(map_sub φ r s).trans ?_⟩
  calc
    _ = (originalCobleDVRActualNormalizedDirectionalRational K v i - originalCobleActualABranchPole K χ j) -
        (originalCobleActualABranchRationalCorrection K χ - originalCobleActualABranchPole K χ j) :=
      congrArg₂ (· - ·) (hr.trans hfrac'.symm) hs
    _ = _ := by ring

end EPIPaperISexticProj.E0AlgebraicSpecialization
