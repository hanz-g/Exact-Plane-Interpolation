import EPIPaperISexticOriginalCobleDVRSecondAxisNativeCoefficients
import EPIPaperISexticOriginalCobleGammaEulerNativeAxisPoleDehom
import EPIPaperICobleStandardBinaryProjPolynomialChart

/-! Each of the three true binary homogeneous pole fractions, evaluated
in exactly the original affine Γ quotient, has its prescribed finite or
reciprocal ordinary polynomial value. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev S := Proj (grade K)
private abbrev B (k : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X k)

def originalCobleDVRSecondAxisNativeChartRead
    (U : (Y K v).affineOpens) (V : (S K).Opens)
    (hV : ⊤ ≤ (originalCobleDVRSecondAxisNativeToBinary K v U) ⁻¹ᵁ V)
    (k : Fin 2) (hB : V ≤ B K k) : standardBinaryChartRing K k →+* D K v U :=
  (originalCobleDVRSecondAxisNativeRead K v U V hV).comp
    (((S K).presheaf.map (homOfLE hB).op).hom.comp
      ((Proj.awayToSection (grade K) (MvPolynomial.X k : Poly K)).hom))

abbrev originalCobleDVRSecondAxisNativePolyRead
    (U : (Y K v).affineOpens) (V : (S K).Opens)
    (hV : ⊤ ≤ (originalCobleDVRSecondAxisNativeToBinary K v U) ⁻¹ᵁ V)
    (k : Fin 2) (hB : V ≤ B K k) : K[X] →+* D K v U :=
  (originalCobleDVRSecondAxisNativeChartRead K v U V hV k hB).comp
    (standardBinaryHomogenizeChart K k)

private theorem true_axis_pole_dispatch
    (U : (Y K v).affineOpens) (V : (S K).Opens)
    (hV : ⊤ ≤ (originalCobleDVRSecondAxisNativeToBinary K v U) ⁻¹ᵁ V)
    (k : Fin 2) (hB : V ≤ B K k) (i : Fin 3) (r : K[X])
    (hr : standardBinaryDehom K k (originalCobleGammaEulerNativePoleRatio K k i) = r) :
    originalCobleDVRSecondAxisNativeRead K v U V hV
      (originalCobleGammaEulerPoleValue K k i V hB) =
    originalCobleDVRSecondAxisNativePolyRead K v U V hV k hB r := by
  let F := originalCobleDVRSecondAxisNativeChartRead K v U V hV k hB
  let a := originalCobleGammaEulerNativePoleRatio K k i
  let h := standardBinaryHomogenizeChart K k
  have ha : h r = a := (congrArg h hr).symm.trans (standardBinaryHomogenize_leftInverse K k a)
  change F a=F (h r)
  exact congrArg F ha.symm

theorem originalCobleDVRSecondAxisNativePole_finite
    (U : (Y K v).affineOpens) (V : (S K).Opens)
    (hV : ⊤ ≤ (originalCobleDVRSecondAxisNativeToBinary K v U) ⁻¹ᵁ V)
    (hZ : V ≤ B K 1) (i : Fin 3) :
    originalCobleDVRSecondAxisNativeRead K v U V hV
      (originalCobleGammaEulerPoleValue K 1 i V hZ) =
    originalCobleDVRSecondAxisNativePolyRead K v U V hV 1 hZ
      (Polynomial.X-Polynomial.C (originalCobleEulerPoleParameter K i)) :=
  true_axis_pole_dispatch K v U V hV 1 hZ i _ (originalCobleGammaEulerNativePoleRatio_finite K i)

theorem originalCobleDVRSecondAxisNativePole_reciprocal
    (U : (Y K v).affineOpens) (V : (S K).Opens)
    (hV : ⊤ ≤ (originalCobleDVRSecondAxisNativeToBinary K v U) ⁻¹ᵁ V)
    (hX : V ≤ B K 0) (i : Fin 3) :
    originalCobleDVRSecondAxisNativeRead K v U V hV
      (originalCobleGammaEulerPoleValue K 0 i V hX) =
    originalCobleDVRSecondAxisNativePolyRead K v U V hV 0 hX
      (1-Polynomial.C (originalCobleEulerPoleParameter K i)*Polynomial.X) :=
  true_axis_pole_dispatch K v U V hV 0 hX i _ (originalCobleGammaEulerNativePoleRatio_infinite K i)

end EPIPaperISexticProj.E0AlgebraicSpecialization
