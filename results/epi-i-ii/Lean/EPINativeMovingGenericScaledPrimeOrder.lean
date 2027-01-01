import EPINativeMovingGenericPrimeNonvanishing
import EPINativeScalarPrimeOrder
import EPINativeCartierPulledCombinationOrder
import EPINativeCartierGeneratingSectionOrder

/-! The actual generic member of an original complete fixed-free
Cartier moving line, after one common rational scaling of its
complete basis, has order exactly the negative shifted Weil
coefficient at each genuine reduced scalar prime over an original
prime. The common scale, basis, marked prime and rate variables are
unchanged. No Cartier lift or independent generic row is assumed. -/
namespace EPI.NativeMovingGenericScaledPrimeOrder
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules SchemeWeilDivisor
open EPI.NativeMovingCartierPrimeAvoidance EPI.NativeGenericRestrictionNonzero
open EPI.NativeCartierRationalSectionBasis
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] IsNormalScheme.of_uniqueFactorizationMonoid_stalk

theorem actual_native_moving_generic_scaled_prime_order
    {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    {X X' : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    [IsIntegral X'] [IsLocallyNoetherian X']
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ x : X', UniqueFactorizationMonoid (X'.presheaf.stalk x)]
    [X.Over (Spec (CommRingCat.of k))] [IsProper (X ↘ Spec (CommRingCat.of k))]
    [X'.Over (Spec (CommRingCat.of (FractionRing (MvPolynomial (Fin n) k))))]
    [Nonempty (⊤ : X.Opens)]
    (g : X' ⟶ X)
    (H : IsPullback g (X' ↘ Spec (CommRingCat.of (FractionRing (MvPolynomial (Fin n) k))))
      (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k (FractionRing (MvPolynomial (Fin n) k))))))
    (D : SchemeWeilDivisor X)
    (hMove : ∀ y : CodimensionOnePoint X, ∃ a : Additive X.functionFieldˣ,
      0 ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor a ∧
      (D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor a) y = 0)
    (η : CodimensionOnePoint X) (ξ : CodimensionOnePoint X')
    (hξ : g (ξ : X') = (η : X))
    (b : Module.Basis (Fin (n+1)) k Γ((actualMovingLine D).obj,⊤))
    (scale : X.functionFieldˣ) :
    let _ : GeometricallyIntegral g :=
      (NativeScalarPrimePullback.actual_native_integral_scalar_basechange
        (X ↘ Spec (CommRingCat.of k))
        (X' ↘ Spec (CommRingCat.of (FractionRing (MvPolynomial (Fin n) k)))) g H).1
    let C := equivCartierDivisorOfUniqueFactorizationMonoid D
    let f (i : Fin (n+1)) := nativeCartierRationalRead k C (b i)
    let F := g.functionFieldMap.hom ((scale : X.functionField) * f 0) +
      ∑ i : Fin n, algebraMap (FractionRing (MvPolynomial (Fin n) k)) X'.functionField (genericRate (k:=k) i) *
        g.functionFieldMap.hom ((scale : X.functionField) * f i.succ)
    F ≠ 0 ∧ X'.ord F (ξ : X') =
      -WeilDivisor.coeff (D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul scale)) η := by
  classical
  intro hGI C f F
  let _ : GeometricallyIntegral g := hGI
  let K := FractionRing (MvPolynomial (Fin n) k)
  let β : X.functionField →+* X'.functionField := g.functionFieldMap.hom
  let bC : Fin (n+1) → Γ(C.sheaf,⊤) := b
  obtain ⟨j,hFrame,hS⟩ :=
    NativeMovingGenericPrimeNonvanishing.actual_native_moving_generic_prime_nonvanishing
      g H D hMove η ξ hξ b
  have hFrame' : g (ξ : X') ∈ C.sheaf.nonvanishingLocus (bC j) := by
    rw [hξ]
    exact hFrame
  let F₀ : X'.functionField := β (f 0) + ∑ i : Fin n,
    algebraMap K X'.functionField (genericRate (k:=k) i) * β (f i.succ)
  obtain ⟨hF₀NZ,hOrd₀⟩ :
      F₀ ≠ 0 ∧ X'.ord F₀ (ξ : X') = X'.ord (β (f j)) (ξ : X') :=
    NativeCartierPulledCombinationOrder.actual_native_cartier_pulled_combination_order_nonzero
      g C bC (fun i => genericRate (k:=k) i) ξ j hFrame' hS
  have hCW : C.toWeilDivisor = D := toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid D
  have hFrameOrd : X.ord (f j) (η : X) = -WeilDivisor.coeff D η :=
    (NativeCartierGeneratingSectionOrder.actual_native_cartier_generating_section_order
      (k:=k) C (bC j) η hFrame).trans (congrArg (fun W : SchemeWeilDivisor X =>
        -WeilDivisor.coeff W η) hCW)
  have hBase (r : X.functionField) :
      X'.ord (β r) (ξ : X') = X.ord r (η : X) :=
    NativeScalarPrimeOrder.actual_native_scalar_prime_order
      (X ↘ Spec (CommRingCat.of k))
      (X' ↘ Spec (CommRingCat.of K)) g H η ξ hξ r
  have hOrdF₀ : X'.ord F₀ (ξ : X') = -WeilDivisor.coeff D η :=
    hOrd₀.trans ((hBase (f j)).trans hFrameOrd)
  have hScaleNZ : β (scale : X.functionField) ≠ 0 :=
    (map_ne_zero_iff _ β.injective).mpr scale.ne_zero
  have hMul : F = β (scale : X.functionField) * F₀ := by
    change β ((scale : X.functionField) * f 0) + ∑ i : Fin n,
      algebraMap K X'.functionField (genericRate (k:=k) i) * β ((scale : X.functionField) * f i.succ) =
      β (scale : X.functionField) *
        (β (f 0) + ∑ i : Fin n, algebraMap K X'.functionField (genericRate (k:=k) i) * β (f i.succ))
    simp only [map_mul,mul_add,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨fun h0 => (mul_ne_zero hScaleNZ hF₀NZ) (hMul.symm.trans h0),?_⟩
  calc
    _ = X'.ord (β (scale : X.functionField) * F₀) (ξ : X') :=
      congrArg (fun r : X'.functionField => X'.ord r (ξ : X')) hMul
    _ = X'.ord (β (scale : X.functionField)) (ξ : X') + X'.ord F₀ (ξ : X') :=
      Scheme.ord_mul hScaleNZ hF₀NZ
    _ = X.ord (scale : X.functionField) (η : X) + (-WeilDivisor.coeff D η) := by
      rw [hBase,hOrdF₀]
    _ = _ := by
      rw [WeilDivisor.coeff_sub,coeff_principalDivisor]
      exact (show X.ord (scale : X.functionField) (η : X) + (-WeilDivisor.coeff D η) =
        -(WeilDivisor.coeff D η - X.ord (scale : X.functionField) (η : X)) from by ring)

end
end EPI.NativeMovingGenericScaledPrimeOrder
