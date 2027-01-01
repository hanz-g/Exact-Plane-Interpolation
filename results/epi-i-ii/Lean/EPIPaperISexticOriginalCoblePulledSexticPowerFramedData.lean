import EPIPaperISexticOriginalCobleSexticPowerNativePlaneFrame
import EPIActualNativeFramedScalarData

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualNativeFramedScalarData
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]

def originalCoblePlaneSexticPowerFramedData (q e : ℕ) (i : Fin 3) :
    NativeFramedCoefficient (originalCoblePlaneSexticPowerMul K q (e : ℤ))
      (originalCobleSexticPowerFrameOpen K i)
      (originalCoblePlaneSexticPowerChartCoefficient K q i) :=
  ⟨originalCobleSexticPowerTwistFrame K (e : ℤ) i,
    originalCobleSexticPowerTwistFrame K ((e : ℤ) + ((6*q : ℕ) : ℤ)) i,
    originalCoblePlaneSexticPowerMul_native_framed K q e i⟩

def originalCoblePulledSexticPowerFramedData {X : Scheme.{u}}
    (f : X ⟶ Proj (planeGrade K)) (q e : ℕ) (i : Fin 3)
    (V : X.Opens) (hV : V ≤ f ⁻¹ᵁ originalCobleSexticPowerFrameOpen K i) :
    NativeFramedCoefficient ((pullback f).map (originalCoblePlaneSexticPowerMul K q (e : ℤ))) V
      (f.appLE (originalCobleSexticPowerFrameOpen K i) V hV
        (originalCoblePlaneSexticPowerChartCoefficient K q i)) :=
  pullNativeFramedCoefficient f V hV (originalCoblePlaneSexticPowerFramedData K q e i)

end EPIPaperISexticProj
