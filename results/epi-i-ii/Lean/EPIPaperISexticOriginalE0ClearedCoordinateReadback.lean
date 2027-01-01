import EPIPaperISexticActualAffineImageE0CotangentMap

/-! Clear denominators in the coordinates B/A and C/A of the affine image, using the same
parameter and unit in the ring homomorphism and all three identities. -/
noncomputable section

open HomogeneousLocalization

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem actualE0Factor_coordinate_B (K : Type*) [Field K] :
    actualImageFactorRing K (actualAffineImageJetCoord K 0) = ratioBA K := by
  have h := RingHom.congr_fun (actualImageFactorRing_comp K) (MvPolynomial.X (0 : Fin 2))
  change actualImageFactorRing K (actualAffineImageJetCoord K 0) =
    affinePlaneMap K (MvPolynomial.X (0 : Fin 2)) at h
  change actualImageFactorRing K (actualAffineImageJetCoord K 0) =
    chartPullback K ((planeWrite K) (MvPolynomial.X (0 : Fin 2))) at h
  rw [planeWrite, MvPolynomial.aeval_X] at h
  have hFin : Fin.succ (0 : Fin 2) = (1 : Fin 3) := by decide
  rw [hFin] at h
  exact h.trans (chartPullback_Y1 K)

private theorem actualE0Factor_coordinate_C (K : Type*) [Field K] :
    actualImageFactorRing K (actualAffineImageJetCoord K 1) = ratioCA K := by
  have h := RingHom.congr_fun (actualImageFactorRing_comp K) (MvPolynomial.X (1 : Fin 2))
  change actualImageFactorRing K (actualAffineImageJetCoord K 1) =
    affinePlaneMap K (MvPolynomial.X (1 : Fin 2)) at h
  change actualImageFactorRing K (actualAffineImageJetCoord K 1) =
    chartPullback K ((planeWrite K) (MvPolynomial.X (1 : Fin 2))) at h
  rw [planeWrite, MvPolynomial.aeval_X] at h
  have hFin : Fin.succ (1 : Fin 2) = (2 : Fin 3) := by decide
  rw [hFin] at h
  exact h.trans (chartPullback_Y2 K)

theorem literalOriginalE0Read_BA_mul_sq (K : Type*) [Field K] (a : K) (u : IsUnit a) :
    actualAffineImageParamRead K a u (actualAffineImageJetCoord K 0) * a^2 =
      a^6 + a := by
  change paramAtA (RingHom.id K) u
    (actualImageFactorRing K (actualAffineImageJetCoord K 0)) * a^2 = _
  rw [actualE0Factor_coordinate_B K]
  have h := away_ratio_mul (grade K) (paramPolynomial (RingHom.id K) a)
    (unitA (RingHom.id K) u) (a := formB K) (formA_grade K)
    (by simpa only [one_nsmul] using formB_grade K)
  change paramAtA (RingHom.id K) u (ratioBA K) *
    paramPolynomial (RingHom.id K) a (formA K) =
    paramPolynomial (RingHom.id K) a (formB K) at h
  rw [param_A, param_B] at h
  exact h

/-- Exact first-power denominator for the Hessian specialization. -/
theorem literalOriginalE0Read_BA_mul (K : Type*) [Field K] (a : K) (u : IsUnit a) :
    actualAffineImageParamRead K a u (actualAffineImageJetCoord K 0) * a =
      a^5 + 1 := by
  let x : K := actualAffineImageParamRead K a u (actualAffineImageJetCoord K 0)
  change x*a = a^5+1
  have h : x*a^2 = a^6+a := literalOriginalE0Read_BA_mul_sq K a u
  apply u.mul_right_cancel
  calc
    x*a*a = x*a^2 := by ring
    _ = a^6+a := h
    _ = (a^5+1)*a := by ring

theorem literalOriginalE0Read_CA_mul_sq (K : Type*) [Field K] (a : K) (u : IsUnit a) :
    actualAffineImageParamRead K a u (actualAffineImageJetCoord K 1) * a^2 =
      89*a^5 + 1 := by
  change paramAtA (RingHom.id K) u
    (actualImageFactorRing K (actualAffineImageJetCoord K 1)) * a^2 = _
  rw [actualE0Factor_coordinate_C K]
  have h := away_ratio_mul (grade K) (paramPolynomial (RingHom.id K) a)
    (unitA (RingHom.id K) u) (a := formC K) (formA_grade K)
    (by simpa only [one_nsmul] using formC_grade K)
  change paramAtA (RingHom.id K) u (ratioCA K) *
    paramPolynomial (RingHom.id K) a (formA K) =
    paramPolynomial (RingHom.id K) a (formC K) at h
  rw [param_A, param_C] at h
  exact h

end EPIPaperISexticProj
