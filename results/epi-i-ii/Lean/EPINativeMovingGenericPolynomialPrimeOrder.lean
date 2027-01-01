import EPINativeMovingGenericScaledPrimeOrder
import EPINativeAffineCoordinateNaturality

/-! Actual primitive polynomial and actual native generic moving
section are the SAME rational function over the independent rate
field. This identifies its native original reduced-prime order with
minus the shifted original coefficient. It is the missing link
between actual native section generativity and the actual generic
affine polynomial used for finite Galois factorization. -/
namespace EPI.NativeMovingGenericPolynomialPrimeOrder
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry SchemeWeilDivisor
open EPI.NativeCartierRationalSectionBasis EPI.NativeMovingCartierPrimeAvoidance
open EPI.NativeGenericRestrictionNonzero
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
private abbrev K (k : Type u) [Field k] (n : ℕ) := FractionRing (MvPolynomial (Fin n) k)
private abbrev R₂ (k : Type u) [Field k] := MvPolynomial (Fin 2) k
private abbrev F₂ (k : Type u) [Field k] := FractionRing (R₂ k)

/-- The exact polynomial in the original affine chart, after
scalar extension along the independent parameter fraction field,
has the native order of the genuine generic moving section with
the very same basis and common rational scale. -/
theorem actual_native_moving_generic_polynomial_prime_order
    {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    {P P' X X' : Scheme.{u}} [IsIntegral P] [IsIntegral P']
    [IsIntegral X] [IsNoetherian X] [IsIntegral X'] [IsLocallyNoetherian X']
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ x : X', UniqueFactorizationMonoid (X'.presheaf.stalk x)]
    [P.Over (Spec (CommRingCat.of k))] [P'.Over (Spec (CommRingCat.of (K k n)))]
    [X.Over (Spec (CommRingCat.of k))] [IsProper (X ↘ Spec (CommRingCat.of k))]
    [X'.Over (Spec (CommRingCat.of (K k n)))] [Nonempty (⊤ : X.Opens)]
    (ρ : P' ⟶ P) (g : X' ⟶ X)
    (H : IsPullback g (X' ↘ Spec (CommRingCat.of (K k n)))
      (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k (K k n)))))
    (β : X ⟶ P) [IsDominant β] (β' : X' ⟶ P') [IsDominant β']
    (hβ : g ≫ β = β' ≫ ρ)
    (j : Spec (CommRingCat.of (R₂ k)) ⟶ P)
    (j' : Spec (CommRingCat.of (R₂ (K k n))) ⟶ P')
    [IsOpenImmersion j] [IsDominant j] [IsOpenImmersion j'] [IsDominant j']
    (hj : j ≫ (P ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (R₂ k))))
    (hj' : j' ≫ (P' ↘ Spec (CommRingCat.of (K k n))) =
      Spec.map (CommRingCat.ofHom (algebraMap (K k n) (R₂ (K k n)))))
    (hChart : j' ≫ ρ = Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k (K k n)))) ≫ j)
    (e : X.functionField ≃ₐ[k] F₂ k) (e' : X'.functionField ≃ₐ[K k n] F₂ (K k n))
    (hRead : ∀ t : P.functionField, e (β.functionFieldMap t) =
      (j.functionFieldAlgEquivOfIsOpenImmersion hj (F₂ k)) t)
    (hRead' : ∀ t : P'.functionField, e' (β'.functionFieldMap t) =
      (j'.functionFieldAlgEquivOfIsOpenImmersion hj' (F₂ (K k n))) t)
    (D : SchemeWeilDivisor X)
    (hMove : ∀ y : CodimensionOnePoint X, ∃ a : Additive X.functionFieldˣ,
      0 ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor a ∧
      (D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor a) y = 0)
    (η : CodimensionOnePoint X) (ξ : CodimensionOnePoint X')
    (hξ : g (ξ : X') = (η : X))
    (b : Module.Basis (Fin (n+1)) k Γ((actualMovingLine D).obj,⊤))
    (scale : X.functionFieldˣ) (c : Fin (n+1) → R₂ k)
    (hc : ∀ i, (scale : X.functionField) *
      nativeCartierRationalRead k (equivCartierDivisorOfUniqueFactorizationMonoid D) (b i) =
        e.symm (algebraMap (R₂ k) (F₂ k) (c i))) :
    let F := MvPolynomial.map (algebraMap k (K k n)) (c 0) + ∑ i : Fin n,
      MvPolynomial.C (algebraMap (MvPolynomial (Fin n) k) (K k n) (MvPolynomial.X i)) *
        MvPolynomial.map (algebraMap k (K k n)) (c i.succ)
    e'.symm (algebraMap (R₂ (K k n)) (F₂ (K k n)) F) ≠ 0 ∧
      X'.ord (e'.symm (algebraMap (R₂ (K k n)) (F₂ (K k n)) F)) (ξ : X') =
      -WeilDivisor.coeff (D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul scale)) η := by
  classical
  intro F
  let _ : GeometricallyIntegral g :=
    (NativeScalarPrimePullback.actual_native_integral_scalar_basechange
      (X ↘ Spec (CommRingCat.of k)) (X' ↘ Spec (CommRingCat.of (K k n))) g H).1
  let μ : R₂ k →+* R₂ (K k n) := MvPolynomial.map (algebraMap k (K k n))
  let _ : IsDominant (Spec.map (CommRingCat.ofHom μ)) := by
    constructor
    change DenseRange (PrimeSpectrum.comap μ)
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical μ).mpr
    rw [(RingHom.injective_iff_ker_eq_bot μ).mp
      (MvPolynomial.map_injective (algebraMap k (K k n)) (algebraMap k (K k n)).injective)]
    exact bot_le
  let _ : IsDominant (j' ≫ ρ) :=
    hChart.symm ▸ inferInstanceAs (IsDominant (Spec.map (CommRingCat.ofHom μ) ≫ j))
  let _ : IsDominant ρ := IsDominant.of_comp j' ρ
  let C := equivCartierDivisorOfUniqueFactorizationMonoid D
  let f (i : Fin (n+1)) := nativeCartierRationalRead k C (b i)
  let T : X'.functionField := g.functionFieldMap.hom ((scale : X.functionField) * f 0) +
    ∑ i : Fin n, algebraMap (K k n) X'.functionField (genericRate (k:=k) i) *
      g.functionFieldMap.hom ((scale : X.functionField) * f i.succ)
  have hT : T ≠ 0 ∧ X'.ord T (ξ : X') =
      -WeilDivisor.coeff (D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
        (Additive.ofMul scale)) η :=
    NativeMovingGenericScaledPrimeOrder.actual_native_moving_generic_scaled_prime_order
      g H D hMove η ξ hξ b scale
  let r : R₂ (K k n) →+* X'.functionField :=
    e'.symm.toRingHom.comp (algebraMap (R₂ (K k n)) (F₂ (K k n)))
  have hTerm (i : Fin (n+1)) :
      g.functionFieldMap.hom ((scale : X.functionField) * f i) = r (μ (c i)) := by
    calc
      _ = g.functionFieldMap (e.symm (algebraMap (R₂ k) (F₂ k) (c i))) :=
        congrArg g.functionFieldMap.hom (hc i)
      _ = _ := NativeAffineCoordinateNaturality.actual_native_blowdown_affine_fraction_naturality
        j j' hj hj' ρ μ hChart β β' g hβ e e' hRead hRead' (c i)
  have hConst (a : K k n) :
      r (MvPolynomial.C a) = algebraMap (K k n) X'.functionField a := by
    change e'.symm (algebraMap (R₂ (K k n)) (F₂ (K k n)) (MvPolynomial.C a)) = _
    exact (congrArg e'.symm
      ((IsScalarTower.algebraMap_apply (K k n) (R₂ (K k n)) (F₂ (K k n)) a).symm)).trans
      (e'.symm.commutes a)
  have hEq : r F = T := by
    change r (μ (c 0) + ∑ i : Fin n, MvPolynomial.C (genericRate (k:=k) i) * μ (c i.succ)) =
      g.functionFieldMap.hom ((scale : X.functionField) * f 0) +
        ∑ i : Fin n, algebraMap (K k n) X'.functionField (genericRate (k:=k) i) *
          g.functionFieldMap.hom ((scale : X.functionField) * f i.succ)
    rw [map_add,map_sum,← hTerm 0]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,hConst,← hTerm (i.succ)]
  change r F ≠ 0 ∧ X'.ord (r F) (ξ : X') = _
  rwa [hEq]

end
end EPI.NativeMovingGenericPolynomialPrimeOrder
