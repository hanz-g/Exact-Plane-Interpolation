import EPIPaperISexticOriginalCobleDVRActualMarkedBranchResidueSurj
import EPIPaperISexticOriginalE0MarkedHessianSpecialization
import EPIPaperISexticOriginalTaylorCoefficientReadback

/-! Specialize the velocity realization to the actual second derivatives
of the literal original dehomogenized sextic, evaluated at the very same
ordered marks used in the first Rees family. Normal scales are still explicit. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- The entries are the actual second partials of F(1,U,V), read at
the literal affine image residue map of the original ordered mark. -/
def originalCobleDVRActualMarkedHessian (i : Fin 10) (j k : Fin 2) : K :=
  let p := originalY0MarkedAffineRead K (originalCobleFinTenOrder i)
  literalSexticAffineEvaluation K (p (actualAffineImageJetCoord K 0))
    (p (actualAffineImageJetCoord K 1))
    (MvPolynomial.pderiv j (MvPolynomial.pderiv k (literalOriginalY0Equation K)))

theorem originalCobleDVRActualMarkedHessian_determinant (i : Fin 10) :
    let H := originalCobleDVRActualMarkedHessian K i
    let p := originalY0MarkedAffineRead K (originalCobleFinTenOrder i)
    H 0 0 * H 1 1 - H 0 1 * H 1 0 =
      -literalSexticActualHessianDiscriminant K (p (actualAffineImageJetCoord K 0))
        (p (actualAffineImageJetCoord K 1)) := by
  dsimp only [originalCobleDVRActualMarkedHessian, literalSexticActualHessianDiscriminant]
  rw [literalOriginalY0Equation_eq_hessianEquation K,
    MvPolynomial.pderiv_comm 1 0 (literalSexticAffineEquation K)]
  ring

theorem originalCobleDVRActualMarkedHessian_det_ne_zero (i : Fin 10) :
    let H := originalCobleDVRActualMarkedHessian K i
    H 0 0 * H 1 1 - H 0 1 * H 1 0 ≠ 0 := by
  dsimp only
  intro h
  exact (neg_ne_zero.mpr
    (originalY0MarkedHessianDiscriminant_ne_zero K (originalCobleFinTenOrder i)))
      ((originalCobleDVRActualMarkedHessian_determinant K i).symm.trans h)

theorem originalCobleDVRMarkedArc_realizes_actual_Hessian_values
    (s ρ : Fin 10 → K × K)
    (hs₀ : ∀ i, (s i).1 ≠ 0) (hs₁ : ∀ i, (s i).2 ≠ 0) :
    ∃ v : Fin 10 → K × K, ∀ i,
      originalCobleMarkedHessianBranchValues K i (originalCobleDVRActualMarkedHessian K i) (s i)
        (PowerSeries.coeff 1 (originalCobleDVRMarkedArc K v i).1,
          PowerSeries.coeff 1 (originalCobleDVRMarkedArc K v i).2) = ρ i :=
  originalCobleDVRMarkedArc_realizes_branch_Hessian_values K
    (originalCobleDVRActualMarkedHessian K) s ρ
    (originalCobleDVRActualMarkedHessian_det_ne_zero K) hs₀ hs₁

end EPIPaperISexticProj.E0AlgebraicSpecialization
