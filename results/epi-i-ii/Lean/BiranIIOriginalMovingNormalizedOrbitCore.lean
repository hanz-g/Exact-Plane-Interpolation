import BiranIIOriginalMovingPrimitiveBasisCore
import EPINativePrimitiveMovingGenericOrbit

/-! Keep the reindexing of the actual primitive moving basis and its
same coordinate/scale, and package the finite Galois factor orbit on
the genuine polynomial of the normalized basis. No scalar surface
geometry is unfolded in this record. -/
namespace BiranII.OriginalMovingNormalizedOrbitCore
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

open BiranII.OriginalMovingRigidCoordinateCore

open BiranII.OriginalMovingPrimitiveBasisCore
private abbrev K (k : Type u) [Field k] (n : ℕ) := FractionRing (MvPolynomial (Fin n) k)

abbrev ratePolynomial (k : Type u) [Field k] {n : ℕ} (c : Fin (n+1) → B k) : B (K k n) :=
  MvPolynomial.map (algebraMap k (K k n)) (c 0) +
    ∑ i : Fin n, MvPolynomial.C
      (algebraMap (MvPolynomial (Fin n) k) (K k n) (MvPolynomial.X i)) *
        MvPolynomial.map (algebraMap k (K k n)) (c i.succ)

structure NativeNormalizedOrbitData
    {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {π : X ⟶ Spec (CommRingCat.of k)} {β : X ⟶ originalPlane k}
    {U : X.Opens} [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [Nonempty (⊤ : X.Opens)] {D : SchemeWeilDivisor X} {n : ℕ}
    (P : NativePrimitiveBasisData X π β U D n) where
  permutation : Fin (n+1) ≃ Fin (n+1)
  b :
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    Module.Basis (Fin (n+1)) k Γ((actualMovingLine D).obj,⊤)
  c : Fin (n+1) → B k
  sectionReindex :
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    ∀ i, b i = P.b (permutation i)
  polynomialReindex : ∀ i, c i = P.c (permutation i)
  basisRead :
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    ∀ i, (P.scale : X.functionField) *
      nativeCartierRationalRead k (equivCartierDivisorOfUniqueFactorizationMonoid D) (b i) =
        P.coordinates.e.symm (algebraMap (B k) (FractionRing (B k)) (c i))
  independent : LinearIndependent k c
  primitive : ∀ f : B k, (∀ i, f ∣ c i) → IsUnit f
  positiveDegree : 0 < (c 0).totalDegree
  genericIrreducible : Irreducible (ratePolynomial k c)
  E : FiniteGaloisIntermediateField (K k n) (AlgebraicClosure (K k n))
  w : B E
  factors : Finset (B E)
  factorNonempty : factors.Nonempty
  orbit : ∀ q, q ∈ factors ↔ ∃ σ : E ≃ₐ[K k n] E, MvPolynomial.map σ.toAlgHom.toRingHom w = q
  absolute : ∀ q ∈ factors, Irreducible q ∧
    EPI.NativeGenericMovingMember.coefficientNormalize q = q ∧
    Irreducible (MvPolynomial.map (algebraMap E (AlgebraicClosure (K k n))) q)
  distinctAbsolute : ∀ q ∈ factors, ∀ s ∈ factors,
    Associated (MvPolynomial.map (algebraMap E (AlgebraicClosure (K k n))) q)
      (MvPolynomial.map (algebraMap E (AlgebraicClosure (K k n))) s) → q = s
  productE : Associated (MvPolynomial.map (algebraMap (K k n) E) (ratePolynomial k c))
    (∏ q ∈ factors, q)
  productL : Associated (MvPolynomial.map (algebraMap (K k n) (AlgebraicClosure (K k n)))
      (ratePolynomial k c))
    (∏ q ∈ factors, MvPolynomial.map (algebraMap E (AlgebraicClosure (K k n))) q)

theorem actual_native_normalized_orbit_data
    {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {π : X ⟶ Spec (CommRingCat.of k)} {β : X ⟶ originalPlane k}
    {U : X.Opens} [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [Nonempty (⊤ : X.Opens)] {D : SchemeWeilDivisor X} {n : ℕ}
    (P : NativePrimitiveBasisData X π β U D n) (hn : 0 < n) : Nonempty (NativeNormalizedOrbitData P) := by
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let D₀ := equivCartierDivisorOfUniqueFactorizationMonoid D
  obtain ⟨ε,b,c,hb,hc,hRead,hInd,hPrim,hDeg,hG,E,w,Tfac,hTfac,hOrbit,hAbs,hDistinct,hProdE,hProdL⟩ :=
    EPI.NativePrimitiveMovingGenericOrbit.actual_native_primitive_moving_generic_orbit
      k D₀ hn P.b P.scale P.coordinates.e P.c P.independent P.primitive P.basisRead
  exact ⟨⟨ε,b,c,hb,hc,hRead,hInd,hPrim,hDeg,hG,E,w,Tfac,hTfac,hOrbit,hAbs,hDistinct,hProdE,hProdL⟩⟩

end
end BiranII.OriginalMovingNormalizedOrbitCore
