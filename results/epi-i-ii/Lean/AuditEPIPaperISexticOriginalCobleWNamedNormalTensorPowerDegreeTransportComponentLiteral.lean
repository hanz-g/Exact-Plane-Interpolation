import EPIPaperISexticOriginalCobleWNamedNormalTensorPowerDegreeTransportComponent
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Literal
open EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativeSiteTensorTrivialFactors
open EPI.SchemeNativeCoverFrameCocycle EPI.ActualNativeRegularIdealTensorPower
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W₀ := W K (v K)
private abbrev pz := originalCobleDVRSecondActualEulerProjection K
private abbrev L := originalActualEulerSeamPositiveLine K
private abbrev Q (n : ℕ) := originalCobleWNamedBidegreeLine K (v K) (pz K) (2*(n:ℤ)) n
private abbrev nf (a : ℤ) (b : ℕ) := originalCobleWNamedBidegreeDegreeSectionFrames K (v K) (pz K) a b

private abbrev Rn (n : ℕ) := originalCobleWNamedBidegreeLine K (v K) (pz K) ((n:ℤ)*2) (n*1)
set_option maxRecDepth 1600 in
theorem literal_originalActualWNamedNormalTensorPowerDegreeComponent (n : ℕ) (T : (W₀ K).Opens) :
    let M : (W₀ K).Modules := Rn K n
    let N : (W₀ K).Modules := Q K n
    let d : M ≅ N := originalActualWNamedNormalTensorPowerDegreeTransport K n
    let a : Γ(M,T) ⟶ Γ(N,T) := originalActualWNamedNormalTensorPowerDegreeComponent K n T
    let b : Γ(M,T) ⟶ Γ(N,T) :=
      Scheme.Modules.Hom.app (X := W₀ K) (M := M) (N := N) d.hom T
    a = b := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization.Literal
