import EPIPaperISexticOriginalCobleDVRSecondWAxisEulerProjection
import EPIPaperISexticOriginalCobleDVRSecondAxisNativePoleRead
import EPIPaperISexticOriginalCobleDVRSecondPuncturedAxisFixedF

/-! Bind the real three marked poles (with their specified moments),
the homogeneous conductor scale, and the two Euler rows to an actual
physical regular pair on the original first family. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev S := Proj (grade K)
private abbrev B (k : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X k)
private abbrev π := originalCobleDVRFirstProjection K v
private abbrev P (j : Fin 3) := Proj.basicOpen (originalCobleDVRPlaneGrading K) (MvPolynomial.X j)
private abbrev b (reciprocal : Bool) : Fin 2 := if reciprocal then 0 else 1
private abbrev j (reciprocal : Bool) : Fin 3 := if reciprocal then 1 else 2

def originalCobleDVRSecondAxisEulerNumerator (reciprocal : Bool) : K[X] :=
  let a₀ := originalCobleEulerPoleParameter K 0
  let a₁ := originalCobleEulerPoleParameter K 1
  let a₂ := originalCobleEulerPoleParameter K 2
  if reciprocal then Polynomial.C (-(a₀*a₁+a₀*a₂+a₁*a₂))+
    Polynomial.C (a₀*a₁*a₂)*Polynomial.X
  else Polynomial.X-Polynomial.C (a₀+a₁+a₂)

theorem originalCobleDVRSecondW_physicalAxisEuler_exists
    (r : OriginalCobleDVRSecondCentralPairIndex K v) (reciprocal : Bool)
    (hP₀ : r.U.val ≤ (π K v) ⁻¹ᵁ P K (j reciprocal))
    (hr : r.tg.val = originalCobleDVRFirstFixedSexticOnAffine K v (j reciprocal)
      r.U (P K (j reciprocal)) le_rfl hP₀)
    (V : (S K).Opens)
    (hV : ⊤ ≤ (originalCobleDVRSecondAxisNativeToBinary K v r.U) ⁻¹ᵁ V)
    (hX : V ≤ B K (b reciprocal))
    (hF : V ≤ Proj.basicOpen (grade K) (forms K (j reciprocal)))
    (hP : V ≤ Proj.basicOpen (grade K) (originalCobleGammaBranchPolynomialHomogeneous K)) :
    let g := originalCobleDVRSecondAxisNativeRead K v r.U V hV
    let f := originalCobleDVRSecondAxisNativePolyRead K v r.U V hV (b reciprocal) hX
    let e := originalCobleDVRSecondCenterAffineChart K v r.U
    let q := originalCobleDVRSecondGlobalWToGamma K v
    let n := originalCobleDVRSecondAxisEulerNumerator K reciprocal
    let p := g (originalCobleGammaBinaryHomogeneousCoeff K (b reciprocal) 20
      (originalCobleGammaBranchPolynomialHomogeneous K)
      (originalCobleGammaBranchPolynomialHomogeneous_grade K) V hX)
    let A := g (originalCobleGammaBinaryHomogeneousCoeff K (b reciprocal) 6
      (forms K (j reciprocal)) (forms_grade K (j reciprocal)) V hX)
    ∃ (a d : (D K v r.U)ˣ)
      (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v r.U r.tτ r.tg),
      (a : D K v r.U)*p^2=A^6 ∧
      (d : D K v r.U)=
        g (originalCobleGammaEulerPoleValue K (b reciprocal) 0 V hX)*
        g (originalCobleGammaEulerPoleValue K (b reciprocal) 1 V hX)*
        g (originalCobleGammaEulerPoleValue K (b reciprocal) 2 V hX) ∧
      r.tg.val = originalCobleDVRFirstFixedSexticOnAffine K v (j reciprocal)
        r.U (P K (j reciprocal)) le_rfl hP₀ ∧
      IsPullback (originalCobleDVRSecondW_axisEulerProjection K v r.U r.tτ r.tg R a
        (f n*(↑(d⁻¹) : D K v r.U)) ((f Polynomial.X)^2) reciprocal)
        (pullback.fst e q) (standardBinaryProjection K) (originalCobleDVRSecondCentreActualToK K v r.U) := by
  obtain ⟨a,ha,d,hd⟩ :=
    originalCobleDVRSecondAxisNativeScale_exists K v r.U V hV (b reciprocal) (j reciprocal) hX hF hP
  obtain ⟨R⟩ := originalCobleDVRSecondGlobalW_ordered_binary_original_chart K v
    r.U r.domain r.tτ r.tg r.pair r.g_regular r.tau_regular
  exact ⟨a,d,R,ha,hd,hr,originalCobleDVRSecondW_axisEulerProjection_cartesian K v
    r.U r.tτ r.tg R a _ _ reciprocal⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
