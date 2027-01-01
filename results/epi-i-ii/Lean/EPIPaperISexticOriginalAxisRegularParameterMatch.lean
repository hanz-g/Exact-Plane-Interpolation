import EPIPaperISexticOriginalAxisRegularStalk
import EPIPaperISexticOriginalBCAxisParameterImage

/-! Identify the actual named-chart origin used for local regularity with the
prior ordered parameter image, by equality of the residue characters. -/
noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

theorem literalOriginalAxisDen_ne_zero (b : Bool) : literalOriginalAxisDen b ≠ 0 := by
  cases b <;> decide

variable (K : Type u) [Field K] [CharZero K] (b : Bool)

theorem literalOriginalAxisNamedOrigin_eq_parameter :
    literalOriginalAxisNamedOrigin K b =
      originalQAxisFromParameter K (literalOriginalAxisDen b) (literalOriginalAxisDen_ne_zero b) := by
  let i := literalOriginalAxisDen b
  let h := literalOriginalAxisDen_ne_zero b
  let q := literalSexticGradedChartQuotient K i
  let A := literalOriginalAxisPlaneWrite K b
  let B := normMap K i
  let w := literalOriginalAxisPolynomialToChart K b
  let W := originalQAxisWrite K i
  let φ := originalQAxisFromParameter K i h
  let θ := originalQAxisUnitEval K i
  have he : φ.comp W = θ := originalQAxisFromParameter_write K i h
  have hC (c : K) : w (MvPolynomial.C c) = W (MvPolynomial.C c) := by
    change q (A (MvPolynomial.C c)) = q (B (MvPolynomial.C c))
    have ha : A (MvPolynomial.C c) = algebraMap K (PlaneChart K i) c := MvPolynomial.aeval_C _ _
    have hb : B (MvPolynomial.C c) = algebraMap K (PlaneChart K i) c := MvPolynomial.aeval_C _ _
    exact congrArg q (ha.trans hb.symm)
  have hX (j : Fin 2) :
      w (MvPolynomial.X j) =
        W (MvPolynomial.X (if j = 0 then 0 else literalOriginalAxisOther b)) := by
    let k : Fin 3 := if j = 0 then 0 else literalOriginalAxisOther b
    let r := EPIPaperISexticChartNorm.awayXRatio (R := K) i k
    have ha : A (MvPolynomial.X j) = r := MvPolynomial.aeval_X _ _
    have hb : B (MvPolynomial.X k) = r := MvPolynomial.aeval_X _ _
    exact congrArg q (ha.trans hb.symm)
  have hw : φ.comp w = literalOriginalAxisOrigin K := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change φ (w (MvPolynomial.C c)) = literalOriginalAxisOrigin K (MvPolynomial.C c)
      have hh : φ (W (MvPolynomial.C c)) = θ (MvPolynomial.C c) :=
        RingHom.congr_fun he (MvPolynomial.C c)
      exact (congrArg φ (hC c)).trans
        (hh.trans ((MvPolynomial.eval₂Hom_C _ _ _ : θ (MvPolynomial.C c) = c).trans
          (MvPolynomial.constantCoeff_C (Fin 2) c).symm))
    · intro j
      let k : Fin 3 := if j = 0 then 0 else literalOriginalAxisOther b
      have hk : k ≠ i := by
        rcases ((show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) j) with rfl | rfl <;>
          cases b <;> decide
      change φ (w (MvPolynomial.X j)) = literalOriginalAxisOrigin K (MvPolynomial.X j)
      have hh : φ (W (MvPolynomial.X k)) = θ (MvPolynomial.X k) :=
        RingHom.congr_fun he (MvPolynomial.X k)
      have hθ : θ (MvPolynomial.X k) = 0 :=
        (originalQAxisUnitEval_X K i k).trans (ite_eq_right hk)
      exact (congrArg φ (hX j)).trans (hh.trans (hθ.trans (MvPolynomial.constantCoeff_X K j).symm))
  apply RingHom.ext
  intro z
  obtain ⟨p, rfl⟩ := literalOriginalAxisPolynomialToChart_surjective K b z
  exact (literalOriginalAxisNamedOrigin_polynomial K b p).trans (RingHom.congr_fun hw p).symm

theorem literalOriginalAxisNamedPoint_eq_parameter :
    literalOriginalAxisNamedPoint K b =
      originalQAxisParameterPoint K (literalOriginalAxisDen b) (literalOriginalAxisDen_ne_zero b) := by
  let i := literalOriginalAxisDen b
  let p := literalOriginalAxisNamedPrime K b
  let p' := originalQAxisParameterPrime K i (literalOriginalAxisDen_ne_zero b)
  have hk : p.asIdeal = p'.asIdeal :=
    congrArg RingHom.ker (literalOriginalAxisNamedOrigin_eq_parameter K b)
  have hp : p = p' := PrimeSpectrum.ext hk
  change originalQAxisChartInclusion K i (p : Spec (CommRingCat.of (LiteralSexticNamedTargetChart K i))) =
    originalQAxisChartInclusion K i (p' : Spec (CommRingCat.of (LiteralSexticNamedTargetChart K i)))
  exact congrArg (fun v : PrimeSpectrum (LiteralSexticNamedTargetChart K i) =>
    originalQAxisChartInclusion K i (v : Spec (CommRingCat.of (LiteralSexticNamedTargetChart K i)))) hp

theorem originalQAxisParameterPoint_stalk_regular :
    IsRegularLocalRing ((LiteralSexticQuotientProj K).presheaf.stalk
      (originalQAxisParameterPoint K (literalOriginalAxisDen b) (literalOriginalAxisDen_ne_zero b))) := by
  rw [← literalOriginalAxisNamedPoint_eq_parameter K b]
  exact literalOriginalAxisNamedStalk_regular K b

end EPIPaperISexticProj
