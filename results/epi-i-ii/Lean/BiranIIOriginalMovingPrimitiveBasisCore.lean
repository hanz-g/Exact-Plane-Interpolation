import BiranIIOriginalMovingRigidCoordinateCore
import BiranIIOriginalFiniteMovingPrimitiveBoundary

/-! The actual primitive moving basis over opaque native X, its fixed
ground and blowdown maps, and its actual affine complement. Original
labelled geometry appears only in the short construction from the
strict primitive boundary; the SAME chosen function-field coordinates
and common scale are stored, never replaced. -/
namespace BiranII.OriginalMovingPrimitiveBasisCore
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

abbrev originalPrimitiveGroundOver {k : Type u} [Field k] [CharZero k]
    {ι : Type v} [Fintype ι] {ρ : Type w} [Fintype ρ] (S : OriginalSurface k ι ρ) :
    S.X.Over (Spec (CommRingCat.of k)) := ⟨S.ground⟩
abbrev originalPrimitivePlaneOver (k : Type u) [Field k] :
    (originalPlane k).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (grade k)⟩
attribute [local instance] originalPrimitiveGroundOver originalPrimitivePlaneOver

structure NativePrimitiveBasisData {k : Type u} [Field k]
    (X : Scheme.{u}) (π : X ⟶ Spec (CommRingCat.of k)) (β : X ⟶ originalPlane k)
    (U : X.Opens) [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [Nonempty (⊤ : X.Opens)] (D : SchemeWeilDivisor X) (n : ℕ) where
  coordinates : NativeCoordinateData X π β
  b :
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    Module.Basis (Fin (n+1)) k Γ((actualMovingLine D).obj,⊤)
  scale : X.functionFieldˣ
  c : Fin (n+1) → B k
  basisRead :
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    ∀ i, (scale : X.functionField) *
      nativeCartierRationalRead k (equivCartierDivisorOfUniqueFactorizationMonoid D) (b i) =
        coordinates.e.symm (algebraMap (B k) (FractionRing (B k)) (c i))
  independent : LinearIndependent k c
  primitive : ∀ f : B k, (∀ i, f ∣ c i) → IsUnit f
  openNonempty : Nonempty U
  primeInOpen :
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    ∀ f : B k, Irreducible f → ∃ z : CodimensionOnePoint X,
      (z : X) ∈ U ∧
      X.ord (coordinates.e.symm (algebraMap (B k) (FractionRing (B k)) f)) z = 1 ∧
      (∀ a : B k, ¬ f ∣ a →
        X.ord (coordinates.e.symm (algebraMap (B k) (FractionRing (B k)) a)) z = 0)
  noAffineCoeff : ∀ z : CodimensionOnePoint X, (z : X) ∈ U →
    (D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul scale)) z = 0

abbrev PrimitiveBasisData
    {k : Type u} [Field k] [CharZero k]
    {ι : Type v} [Fintype ι] {ρ : Type w} [Fintype ρ]
    (S : OriginalSurface k ι ρ) [IsIntegral S.X] [IsNoetherian S.X]
    [∀ x : S.X, UniqueFactorizationMonoid (S.X.presheaf.stalk x)]
    [Nonempty (⊤ : S.X.Opens)] (D : SchemeWeilDivisor S.X) (n : ℕ) :=
  NativePrimitiveBasisData S.X S.ground S.β S.U D n

theorem actual_original_moving_primitive_basis_data
    {k : Type u} [Field k] [CharZero k]
    {ι : Type v} [Fintype ι] {ρ : Type w} [Fintype ρ]
    (S : OriginalSurface k ι ρ) [IsIntegral S.X] [IsNoetherian S.X]
    [∀ x : S.X, UniqueFactorizationMonoid (S.X.presheaf.stalk x)]
    [Nonempty (⊤ : S.X.Opens)] (D : SchemeWeilDivisor S.X) (n : ℕ)
    (hMove : ∀ η : CodimensionOnePoint S.X, ∃ r : Additive S.X.functionFieldˣ,
      0 ≤ D + (WeilDivisor.OrderSystem.ofScheme S.X).principalDivisor r ∧
      (D + (WeilDivisor.OrderSystem.ofScheme S.X).principalDivisor r) η = 0)
    (hDim : Module.finrank k Γ((actualMovingLine D).obj,⊤) = n+1) :
    Nonempty (PrimitiveBasisData S D n) := by
  classical
  have geom := actual_original_finite_second_marked_projective_factorial S.p S.hp S.q S.hq S.hDistinct
  obtain ⟨hP,hDom,e,b,scale,c,hRead,hPrime,hInd,hPrim,hc,hA₀⟩ :=
    actual_original_finite_moving_primitive_boundary S.p S.hp S.q S.hq S.hDistinct D hMove n hDim
  let _ : IsIntegral (originalPlane k) := hP
  let _ : IsDominant S.β := hDom
  let C : CoordinateData S := ⟨hP,inferInstance,geom.2.1,inferInstance,inferInstance,hDom,e,hRead⟩
  have hPrimeU (f : B k) (hf : Irreducible f) :
      ∃ z : CodimensionOnePoint S.X, (z : S.X) ∈ S.U ∧
        S.X.ord (e.symm (algebraMap (B k) (FractionRing (B k)) f)) z = 1 ∧
        (∀ a : B k, ¬ f ∣ a → S.X.ord (e.symm (algebraMap (B k) (FractionRing (B k)) a)) z = 0) := by
    obtain ⟨η,z,_,hz₂,hz₁,hLoc,hOrd,hOther⟩ := hPrime f hf
    have hz : (z : S.X) ∈ S.U :=
      (originalOffBothCentresAffineOpen_mem k S.I S.J (z : S.X)).mpr
        ⟨hz₂,hz₁,⟨(η : Spec (CommRingCat.of (B k))),hLoc.symm⟩⟩
    exact ⟨z,hz,hOrd,hOther⟩
  have hUne : Nonempty S.U := by
    obtain ⟨z,hz,_,_⟩ := hPrimeU (MvPolynomial.X (0 : Fin 2))
      (show Prime (MvPolynomial.X (0 : Fin 2) : B k) from MvPolynomial.prime_X).irreducible
    exact ⟨⟨(z : S.X),hz⟩⟩
  have hC0 (z : CodimensionOnePoint S.X) (hz : (z : S.X) ∈ S.U) :
      (D - (WeilDivisor.OrderSystem.ofScheme S.X).principalDivisor (Additive.ofMul scale)) z = 0 := by
    obtain ⟨hz₂,hz₁,hz₀⟩ := (originalOffBothCentresAffineOpen_mem k S.I S.J (z : S.X)).mp hz
    exact hA₀ z hz₂ hz₁ hz₀

  exact ⟨⟨C,b,scale,c,hc,hInd,hPrim,hUne,hPrimeU,hC0⟩⟩

end
end BiranII.OriginalMovingPrimitiveBasisCore
