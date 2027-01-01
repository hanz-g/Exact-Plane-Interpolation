import EPINativeCartierRationalSectionBasis
import EPINativeCartierWeilNormalComparison
import EPINativeMovingBasisValuation
import EPINativePrimitiveFractionPolynomialBasis
import EPINativePolynomialOrderMultiplicity
import EPINativeMovingCartierPrimeAvoidance

/-! A complete moving line on the actual surface has one primitive
polynomial basis in the chosen actual function-field coordinates.
Its common nonzero rational scale cancels the exact Weil coefficient
at every actual affine polynomial prime of that same surface.
The scale is global and fixed before the prime is chosen. -/
namespace EPI.NativeMovingPrimitiveCoordinateNormalization
open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open TauCeti.AlgebraicGeometry SchemeWeilDivisor
open AlgebraicGeometry.Scheme.Modules
open EPI.NativeCartierRationalSectionBasis EPI.NativeMovingCartierPrimeAvoidance
open EPI.NativeGenericMovingMember EPI.NativeMovingBasisValuation EPI.NativePolynomialOrderMultiplicity
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  [X.Over (Spec (CommRingCat.of k))] [IsProper (X ↘ Spec (CommRingCat.of k))]
  [Nonempty (⊤ : X.Opens)]
attribute [local instance] IsNormalScheme.of_uniqueFactorizationMonoid_stalk
local instance (y : CodimensionOnePoint X) : IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
  IsNormalScheme.isDiscreteValuationRing_stalk _ y.property
local notation "P" => MvPolynomial (Fin 2) k
local notation "K" => FractionRing P

theorem actual_native_fixed_free_primitive_polynomial_basis
    (D : SchemeWeilDivisor X)
    (hMove : ∀ y : CodimensionOnePoint X, ∃ a : Additive X.functionFieldˣ,
      0 ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor a ∧
      (D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor a) y = 0)
    (e : X.functionField ≃ₐ[k] K)
    (hPrime : ∀ p : P, Irreducible p → ∃ z : CodimensionOnePoint X,
      X.ord (e.symm (algebraMap P K p)) z = 1 ∧
      (∀ a : P, ¬ p ∣ a → X.ord (e.symm (algebraMap P K a)) z = 0))
    {m : ℕ} (hDim : Module.finrank k Γ((actualMovingLine D).obj,⊤) = m+1) :
    let C := equivCartierDivisorOfUniqueFactorizationMonoid D
    ∃ (b : Module.Basis (Fin (m+1)) k Γ(C.sheaf,⊤)) (scale : X.functionFieldˣ)
      (c : Fin (m+1) → P),
      LinearIndependent k c ∧
      (∀ p : P, (∀ i, p ∣ c i) → IsUnit p) ∧
      (∀ i, (scale : X.functionField) * nativeCartierRationalRead k C (b i) =
        e.symm (algebraMap P K (c i))) ∧
      (∀ (z : CodimensionOnePoint X) (p : P), Irreducible p →
        X.ord (e.symm (algebraMap P K p)) z = 1 →
        (∀ a : P, ¬ p ∣ a → X.ord (e.symm (algebraMap P K a)) z = 0) →
        (D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul scale)) z = 0) ∧
      (∀ p : P, Irreducible p → ∃ z : CodimensionOnePoint X,
        X.ord (e.symm (algebraMap P K p)) z = 1 ∧
        (∀ a : P, ¬ p ∣ a → X.ord (e.symm (algebraMap P K a)) z = 0) ∧
        (D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul scale)) z = 0) := by
  classical
  intro C
  have hDim' : Module.finrank k Γ(C.sheaf,⊤) = m+1 := hDim
  have hB := actual_native_cartier_rational_section_basis k C
  rw [hDim'] at hB
  obtain ⟨b,hBInd,hBSpan⟩ := hB
  let r (i : Fin (m+1)) := e (nativeCartierRationalRead k C (b i))
  have hr : LinearIndependent k r :=
    hBInd.map' e.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  obtain ⟨scaleK,hScaleK,c,hC,hPrim,hInd⟩ := actual_primitive_fraction_polynomial_basis r hr
  let sX := e.symm scaleK
  have hsX : sX ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr hScaleK
  let scale := Units.mk0 sX hsX
  have hRead (i : Fin (m+1)) :
      (scale : X.functionField) * nativeCartierRationalRead k C (b i) =
        e.symm (algebraMap P K (c i)) := by
    apply e.injective
    calc
      _ = e sX * e (nativeCartierRationalRead k C (b i)) := e.map_mul _ _
      _ = scaleK * r i := congrArg (· * r i) (e.apply_symm_apply scaleK)
      _ = algebraMap P K (c i) := (hC i).symm
      _ = _ := (e.apply_symm_apply _).symm
  let s (i : Fin (m+1)) := Scheme.Modules.Hom.app C.sheafι ⊤ (b i)
  have hSpan : Submodule.span Γ(X,⊤) (Set.range s) = SchemeWeilDivisor.sections D ⊤ := by
    calc
      _ = C.sections ⊤ := hBSpan
      _ = SchemeWeilDivisor.sections C.toWeilDivisor ⊤ :=
        C.actual_sections_eq_toWeilDivisor_normal ⊤
      _ = _ := congrArg (fun A : SchemeWeilDivisor X => SchemeWeilDivisor.sections A ⊤)
        (toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid D)
  have hRead' (i : Fin (m+1)) :
      (scale : X.functionField) * Scheme.rationalFunctionsEquiv (⊤ : X.Opens) (s i) =
        e.symm (algebraMap P K (c i)) :=
    (congrArg ((scale : X.functionField) * ·) (actual_native_cartier_rational_read_apply k C (b i))).symm.trans
      (hRead i)
  have hsNZ (i : Fin (m+1)) :
      Scheme.rationalFunctionsEquiv (⊤ : X.Opens) (s i) ≠ 0 :=
    LinearIndependent.ne_zero i hBInd
  let F : P →+* X.functionField := e.symm.toRingHom.comp (algebraMap P K)
  have hF : Function.Injective F := e.symm.injective.comp (IsFractionRing.injective P K)
  have hCancel (z : CodimensionOnePoint X) (p : P) (hp : Irreducible p)
      (hz : X.ord (e.symm (algebraMap P K p)) z = 1)
      (hOther : ∀ a : P, ¬ p ∣ a → X.ord (e.symm (algebraMap P K a)) z = 0) :
      (D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul scale)) z = 0 := by
    have hPos (i : Fin (m+1)) :
        0 ≤ X.ord ((scale : X.functionField) * Scheme.rationalFunctionsEquiv (⊤ : X.Opens) (s i)) z := by
      rw [hRead' i]
      exact actual_native_polynomial_prime_order_nonnegative F hF z p hp hz hOther (c i)
    have hND : ∃ i, ¬ p ∣ c i := not_forall.mp (fun hh => hp.not_isUnit (hPrim p hh))
    obtain ⟨i,hi⟩ := hND
    have hZero : X.ord ((scale : X.functionField) *
        Scheme.rationalFunctionsEquiv (⊤ : X.Opens) (s i)) z = 0 := by
      rw [hRead' i]
      exact hOther (c i) hi
    have hCoeff := actual_primitive_moving_basis_weil_coefficient D z (hMove z) s hSpan
      scale hPos ⟨i,hsNZ i,hZero⟩
    change WeilDivisor.coeff (D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
      (Additive.ofMul scale)) z = 0
    rw [WeilDivisor.coeff_sub,coeff_principalDivisor,hCoeff]
    exact (show X.ord (scale : X.functionField) (z : X) -
      X.ord (scale : X.functionField) (z : X) = 0 from sub_self _)
  refine ⟨b,scale,c,hInd,hPrim,hRead,hCancel,?_⟩
  intro p hp
  obtain ⟨z,hz,hOther⟩ := hPrime p hp
  exact ⟨z,hz,hOther,hCancel z p hp hz hOther⟩

end
end EPI.NativeMovingPrimitiveCoordinateNormalization
