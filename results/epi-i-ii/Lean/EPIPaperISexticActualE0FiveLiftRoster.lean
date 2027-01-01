import EPIPaperISexticActualE0FiveLiftRosterImage
import EPIPaperISexticActualAffineImageE0Tangent

/-! Transport the true tangent determinant to the literal original ten
pairs, using parameter equality before touching the determinant. -/
noncomputable section

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem actualE0JetCoeff_of_parameter (K : Type*) [Field K]
    {x y : K} (h : x = y) (u : IsUnit x) (v : IsUnit y) (j : Fin 2) :
    actualAffineImageJetCoefficient K x u j = actualAffineImageJetCoefficient K y v j := by
  subst y
  rfl

namespace ActualE0FiveLiftRoster

variable {R : Type*} [CommRing R] {red : R →+* PaperIFiveSextic.F}
  (d : ActualE0FiveLiftRoster R red)
variable {K : Type*} [Field K] (inc : R →+* K) (hinj : Function.Injective inc)

/-- Each original ordered pair has independent actual first-order images. -/
theorem pair_tangent_det_nonzero [CharZero K] (i : ActualE0PairIndex) :
    actualAffineImageJetCoefficient K (inc (d.left i)) (d.left_unit inc hinj i) 0 *
        actualAffineImageJetCoefficient K (inc (d.right i)) (d.right_unit inc hinj i) 1 -
      actualAffineImageJetCoefficient K (inc (d.right i)) (d.right_unit inc hinj i) 0 *
        actualAffineImageJetCoefficient K (inc (d.left i)) (d.left_unit inc hinj i) 1 ≠ 0 := by
  let a : K := inc (d.left i)
  let b : K := inc (d.right i)
  let r : K := inc (d.quotient i.1)
  let u : IsUnit a := d.left_unit inc hinj i
  let v : IsUnit b := d.right_unit inc hinj i
  let w : IsUnit (r*a) := d.ratio_right_unit inc hinj i
  have hs : b = r*a := d.right_parameter inc i
  let A : Fin 2 → K := actualAffineImageJetCoefficient K a u
  let B : Fin 2 → K := actualAffineImageJetCoefficient K b v
  let C : Fin 2 → K := actualAffineImageJetCoefficient K (r*a) w
  have he (j : Fin 2) : C j = B j := actualE0JetCoeff_of_parameter K hs.symm w v j
  have hn : A 0 * C 1 - C 0 * A 1 ≠ 0 :=
    actualAffineImageE0_tangentDet_nonzero K a r u w (d.left_E0 inc i) (d.quotient_E0 inc i)
  have hDelta : A 0 * C 1 - C 0 * A 1 = A 0 * B 1 - B 0 * A 1 :=
    congrArg₂ (fun x y : K => x-y) (congrArg (fun x : K => A 0*x) (he 1))
      (congrArg (fun x : K => x*A 1) (he 0))
  change A 0 * B 1 - B 0 * A 1 ≠ 0
  exact fun hz => hn (hDelta.trans hz)

end ActualE0FiveLiftRoster
end EPIPaperISexticProj
