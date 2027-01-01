import BiranIIOriginalMovingNormalizedOrbitCore
import EPINativeMovingGenericPolynomialPrimeOrder
import EPINativeGaloisSignedDivisorDescent

/-! Signed divisor quotient from the actual original generic member
and its genuine finite Galois factors, on opaque native schemes and
the actual rigid Cartesian scalar bridges. The coordinate/core data
remove the old enormous original marked telescope while keeping the
same affine coordinate and common scale. -/
namespace BiranII.NativeMovingRigidSignedOrbitCore
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open TauCeti.AlgebraicGeometry SchemeWeilDivisor Scheme.CartierDivisor
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open EPIPaperI.OriginalX0MarkedPointNativeReadback
open BiranII.OriginalMovingScalarTower BiranII.OriginalAffineFactorOpen
open BiranII.OriginalFiniteMovingPrimitiveBoundary
open BiranII.OriginalFiniteSecondMarkedProjectiveFactorial
open BiranII.OriginalFiniteTwoStageRationalFunctionField
open EPI.NativeMovingCartierPrimeAvoidance EPI.NativeCartierRationalSectionBasis
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v w
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion
private abbrev B (k : Type u) [Field k] := MvPolynomial (Fin 2) k
private abbrev K (k : Type u) [Field k] (n : ℕ) := FractionRing (MvPolynomial (Fin n) k)

/-- Canonical existing fraction-ring scalar structures, elaborated once
over an opaque coefficient field rather than a deep Galois projection. -/
abbrev nativeFractionAlgebra (F : Type u) [Field F] : Algebra F (FractionRing (B F)) :=
  inferInstance

abbrev nativeFractionSMul (F : Type u) [Field F] : SMul F (FractionRing (B F)) :=
  inferInstance

attribute [local instance 2100] nativeFractionAlgebra nativeFractionSMul

open BiranII.OriginalMovingRigidCoordinateCore BiranII.OriginalMovingPrimitiveBasisCore
open BiranII.OriginalMovingNormalizedOrbitCore

theorem actual_native_rigid_signed_orbit
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ}
    {X X_K X_E : Scheme.{u}} {π : X ⟶ Spec (CommRingCat.of k)}
    {β : X ⟶ originalPlane k} {U : X.Opens}
    [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [Nonempty (⊤ : X.Opens)]
    (D : SchemeWeilDivisor X)
    (P : NativePrimitiveBasisData X π β U D n)
    (R : NativeNormalizedOrbitData P)
    {πK : X_K ⟶ Spec (CommRingCat.of (K k n))} {βK : X_K ⟶ originalPlane (K k n)}
    {UK : X_K.Opens}
    {πE : X_E ⟶ Spec (CommRingCat.of R.E)} {βE : X_E ⟶ originalPlane R.E}
    {UE : X_E.Opens}
    (a_K : ScalarBridge (k:=k) (L:=K k n) β βK π πK U UK)
    (a_E : ScalarBridge (k:=K k n) (L:=(R.E : Type u)) βK βE πK πE UK UE)
    (CK : NativeCoordinateData X_K πK βK) (CE : NativeCoordinateData X_E πE βE)
    (hβGroundE : βE ≫ Proj.toSpecCoeff (grade R.E) = πE)
    (hMove : ∀ η : CodimensionOnePoint X, ∃ r : Additive X.functionFieldˣ,
      0 ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor r ∧
      (D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor r) η = 0) :
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : X_E.Over (Spec (CommRingCat.of R.E)) := ⟨πE⟩
    let _ : IsIntegral X_E := CE.surfaceIntegral
    let _ : IsNoetherian X_E := CE.noetherian
    let a := a_K.comp a_E
    let A := D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul P.scale)
    ∃ Csign : SchemeWeilDivisor X,
      A = (R.factors.card : ℤ) • Csign ∧
      (∀ η : CodimensionOnePoint X, WeilDivisor.coeff A η = 0 → WeilDivisor.coeff Csign η = 0) ∧
      (∀ (η : CodimensionOnePoint X) (ξ : CodimensionOnePoint X_E),
        a.surfaceProj (ξ : X_E) = (η : X) →
        WeilDivisor.coeff Csign η =
          -X_E.ord (CE.e.symm (algebraMap (B R.E) (FractionRing (B R.E)) R.w)) (ξ : X_E)) ∧
      weilToLineBundleClassHom X D = (R.factors.card : ℤ) • weilToLineBundleClassHom X Csign ∧
      (∀ z : CodimensionOnePoint X, (z : X) ∈ U → WeilDivisor.coeff Csign z = 0) ∧
      (∀ f : B k, Irreducible f → ∃ z : CodimensionOnePoint X,
        X.ord (P.coordinates.e.symm (algebraMap (B k) (FractionRing (B k)) f)) z = 1 ∧
        (∀ b : B k, ¬ f ∣ b →
          X.ord (P.coordinates.e.symm (algebraMap (B k) (FractionRing (B k)) b)) z = 0) ∧
        WeilDivisor.coeff Csign z = 0) := by
  classical
  intro _ovX _ovE intE noethE a A
  let E := (R.E : Type u)
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : X_K.Over (Spec (CommRingCat.of (K k n))) := ⟨πK⟩
  let _ : X_E.Over (Spec (CommRingCat.of E)) := ⟨πE⟩
  let _ : (originalPlane k).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (grade k)⟩
  let _ : (originalPlane (K k n)).Over (Spec (CommRingCat.of (K k n))) :=
    ⟨Proj.toSpecCoeff (grade (K k n))⟩
  let _ : (originalPlane E).Over (Spec (CommRingCat.of E)) := ⟨Proj.toSpecCoeff (grade E)⟩
  let _ : IsIntegral X_K := CK.surfaceIntegral
  let _ : IsNoetherian X_K := CK.noetherian
  let _ : ∀ x : X_K, UniqueFactorizationMonoid (X_K.presheaf.stalk x) := CK.factorial
  let _ : IsIntegral X_E := intE
  let _ : IsNoetherian X_E := noethE
  let _ : ∀ x : X_E, UniqueFactorizationMonoid (X_E.presheaf.stalk x) := CE.factorial
  let _ : IsIntegral (originalPlane k) := P.coordinates.planeIntegral
  let _ : IsIntegral (originalPlane (K k n)) := CK.planeIntegral
  let _ : IsIntegral (originalPlane E) := CE.planeIntegral
  let _ : IsDominant β := P.coordinates.dominant
  let _ : IsDominant βK := CK.dominant
  let _ : IsDominant βE := CE.dominant
  let _ : IsProper (X ↘ Spec (CommRingCat.of k)) := by
    change IsProper π
    exact P.coordinates.proper
  let G : B (K k n) := ratePolynomial k R.c
  let e : X.functionField ≃ₐ[k] FractionRing (B k) := P.coordinates.e
  let eK : X_K.functionField ≃ₐ[K k n] FractionRing (B (K k n)) := CK.e
  let eE : X_E.functionField ≃ₐ[E] FractionRing (B E) := CE.e
  let a_KE := a_K.comp a_E
  have hCartK : IsPullback a_K.surfaceProj
      (X_K ↘ Spec (CommRingCat.of (K k n))) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k (K k n)))) := by
    change IsPullback a_K.surfaceProj πK π _
    exact a_K.surfaceCartesian
  have hCartE : IsPullback a_E.surfaceProj
      (X_E ↘ Spec (CommRingCat.of E)) (X_K ↘ Spec (CommRingCat.of (K k n)))
      (Spec.map (CommRingCat.ofHom (algebraMap (K k n) E))) := by
    change IsPullback a_E.surfaceProj πE πK _
    exact a_E.surfaceCartesian
  have hCartKE : IsPullback a_KE.surfaceProj
      (X_E ↘ Spec (CommRingCat.of E)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k E))) := by
    change IsPullback a_KE.surfaceProj πE π _
    exact a_KE.surfaceCartesian
  have hGen (η : CodimensionOnePoint X) (ξ : CodimensionOnePoint X_K)
      (hξ : a_K.surfaceProj (ξ : X_K) = (η : X)) :
      X_K.ord (eK.symm (algebraMap (B (K k n)) (FractionRing (B (K k n))) G)) (ξ : X_K) =
        -WeilDivisor.coeff A η :=
    (EPI.NativeMovingGenericPolynomialPrimeOrder.actual_native_moving_generic_polynomial_prime_order
      (k:=k) (n:=n) (P:=originalPlane k) (P':=originalPlane (K k n)) (X:=X) (X':=X_K)
      a_K.planeProj a_K.surfaceProj hCartK β βK a_K.betaComm
      (parameterization k) (parameterization (K k n)) originalParameterization_overCoefficients
      originalParameterization_overCoefficients a_K.affineComm e eK P.coordinates.readback
      CK.readback D hMove η ξ hξ R.b P.scale R.c R.basisRead).2
  obtain ⟨Csign,hA,hZero,hCoeffE,hClass⟩ :=
    EPI.NativeGaloisSignedDivisorDescent.actual_native_galois_signed_divisor_descent
      (k:=k) (L:=K k n) (E:=E) (P:=originalPlane k) (PL:=originalPlane (K k n))
      (PE:=originalPlane E) (X:=X) (XL:=X_K) (XE:=X_E)
      a_K.surfaceProj a_KE.surfaceProj a_E.surfaceProj hCartK hCartKE hCartE rfl
      a_KE.planeProj a_E.planeProj a_KE.planeCartesian
      β βK βE a_KE.betaComm a_E.betaComm hβGroundE
      (parameterization k) (parameterization (K k n)) (parameterization E)
      originalParameterization_overCoefficients originalParameterization_overCoefficients
      a_KE.affineComm a_E.affineComm eK eE CK.readback CE.readback
      D P.scale G R.genericIrreducible R.w R.factors R.factorNonempty R.orbit
      (fun q hq => (R.absolute q hq).1) R.productE hGen
  have hC0 (z : CodimensionOnePoint X) (hz : (z : X) ∈ U) :
      WeilDivisor.coeff Csign z = 0 :=
    hZero z (P.noAffineCoeff z hz)
  refine ⟨Csign,hA,hZero,hCoeffE,hClass,hC0,?_⟩
  intro f hf
  obtain ⟨z,hz,hOrd,hOther⟩ := P.primeInOpen f hf
  exact ⟨z,hOrd,hOther,hC0 z hz⟩

end
end BiranII.NativeMovingRigidSignedOrbitCore
