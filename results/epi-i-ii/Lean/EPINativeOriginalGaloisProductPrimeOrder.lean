import EPINativeOriginalGaloisOrbitPrimeOrder
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! The genuine original scalar-prime valuation of the generic
polynomial is the number of actual finite conjugates times their
common order. The unit in the associated factor product is an
actual constant, hence has zero native order. No effectivity or
divisor divisibility is assumed here. -/
namespace EPI.NativeOriginalGaloisProductPrimeOrder
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry MvPolynomial Finset
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem scalar_order_zero
    {E : Type u} [Field E] {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [Y.Over (Spec (CommRingCat.of E))]
    (a : E) (ha : IsUnit a) (y : Y) :
    Y.ord (algebraMap E Y.functionField a) y = 0 := by
  let _ : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y,by simp⟩⟩
  let s : Γ(Y,⊤) := (Y.baseRingToStructurePresheaf E).app (Opposite.op (⊤ : Y.Opens)) a
  have hs : IsUnit s := ha.map ((Y.baseRingToStructurePresheaf E).app
    (Opposite.op (⊤ : Y.Opens))).hom
  have hRead : Y.germToFunctionField ⊤ s = algebraMap E Y.functionField a :=
    Scheme.germToFunctionField_baseRingToStructurePresheaf_app ⊤ a
  exact (congrArg (fun f : Y.functionField => Y.ord f y) hRead.symm).trans
    (Scheme.ord_of_isUnit hs (show y ∈ (⊤ : Y.Opens) from Set.mem_univ _))

private theorem associated_polynomial_product_order
    {E : Type u} [Field E] {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [Y.Over (Spec (CommRingCat.of E))]
    (e : Y.functionField ≃ₐ[E] FractionRing (MvPolynomial (Fin 2) E))
    (p w : MvPolynomial (Fin 2) E) (S : Finset (MvPolynomial (Fin 2) E))
    (hp : p ≠ 0) (hNZ : ∀ q ∈ S, q ≠ 0) (hProd : Associated p (∏ q ∈ S, q))
    (y : Y)
    (hEqual : ∀ q ∈ S,
      Y.ord (e.symm (algebraMap (MvPolynomial (Fin 2) E)
        (FractionRing (MvPolynomial (Fin 2) E)) q)) y =
      Y.ord (e.symm (algebraMap (MvPolynomial (Fin 2) E)
        (FractionRing (MvPolynomial (Fin 2) E)) w)) y) :
    Y.ord (e.symm (algebraMap (MvPolynomial (Fin 2) E)
      (FractionRing (MvPolynomial (Fin 2) E)) p)) y =
      (S.card : ℤ) * Y.ord (e.symm (algebraMap (MvPolynomial (Fin 2) E)
        (FractionRing (MvPolynomial (Fin 2) E)) w)) y := by
  classical
  let B := MvPolynomial (Fin 2) E
  let K := FractionRing B
  let r : B →+* Y.functionField := e.symm.toRingHom.comp (algebraMap B K)
  have hr : Function.Injective r := e.symm.injective.comp (IsFractionRing.injective B K)
  obtain ⟨u,hu⟩ := hProd
  obtain ⟨a,ha,huA⟩ := isUnit_iff_eq_C_of_isReduced.mp (u.isUnit : IsUnit (u : B))
  have hpoly : p * C a = ∏ q ∈ S, q :=
    (congrArg (p * ·) huA).symm.trans hu
  have hEq : r p * r (C a) = ∏ q ∈ S, r q := by
    rw [← map_mul,hpoly,map_prod]
  have hCRead : r (C a) = algebraMap E Y.functionField a := by
    change e.symm (algebraMap B K (C a)) = _
    exact (congrArg e.symm ((IsScalarTower.algebraMap_apply E B K a).symm)).trans
      (e.symm.commutes a)
  have haOrd : Y.ord (r (C a)) y = 0 :=
    (congrArg (fun f : Y.functionField => Y.ord f y) hCRead).trans
      (scalar_order_zero a ha y)
  have hC0 : r (C a) ≠ 0 := ((ha.map (C : E →+* B)).map r).ne_zero
  have hp0 : r p ≠ 0 := (map_ne_zero_iff r hr).mpr hp
  have hq0 (q : B) (hq : q ∈ S) : r q ≠ 0 := (map_ne_zero_iff r hr).mpr (hNZ q hq)
  change Y.ord (r p) y = (S.card : ℤ) * Y.ord (r w) y
  calc
    _ = Y.ord (r p * r (C a)) y := by
      rw [Scheme.ord_mul hp0 hC0,haOrd,add_zero]
    _ = Y.ord (∏ q ∈ S, r q) y := congrArg (fun f : Y.functionField => Y.ord f y) hEq
    _ = ∑ q ∈ S, Y.ord (r q) y := Scheme.ord_prod y S r hq0
    _ = ∑ _q ∈ S, Y.ord (r w) y := Finset.sum_congr rfl hEqual
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem actual_native_same_original_galois_product_prime_order
    {k F E : Type u} [Field k] [IsAlgClosed k] [Field F] [Field E]
    [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
    {P P' X X' : Scheme.{u}} [IsIntegral P'] [IsIntegral X] [IsIntegral X']
    [IsLocallyNoetherian X] [IsLocallyNoetherian X']
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ x : X', UniqueFactorizationMonoid (X'.presheaf.stalk x)]
    [P.Over (Spec (CommRingCat.of k))] [P'.Over (Spec (CommRingCat.of E))]
    [X.Over (Spec (CommRingCat.of k))] [X'.Over (Spec (CommRingCat.of E))]
    (ρ : P' ⟶ P) (g : X' ⟶ X)
    (HP : IsPullback ρ (P' ↘ Spec (CommRingCat.of E)) (P ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k E))))
    (HX : IsPullback g (X' ↘ Spec (CommRingCat.of E)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k E))))
    (β : X ⟶ P) (β' : X' ⟶ P') [IsDominant β']
    (hβ : g ≫ β = β' ≫ ρ)
    (hβGround : β' ≫ (P' ↘ Spec (CommRingCat.of E)) = (X' ↘ Spec (CommRingCat.of E)))
    (j : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ P)
    (j' : Spec (CommRingCat.of (MvPolynomial (Fin 2) E)) ⟶ P')
    [IsOpenImmersion j'] [IsDominant j']
    (hj' : j' ≫ (P' ↘ Spec (CommRingCat.of E)) =
      Spec.map (CommRingCat.ofHom (algebraMap E (MvPolynomial (Fin 2) E))))
    (hChart : j' ≫ ρ = Spec.map
      (CommRingCat.ofHom (MvPolynomial.map (algebraMap k E))) ≫ j)
    (e : X'.functionField ≃ₐ[E] FractionRing (MvPolynomial (Fin 2) E))
    (hRead : ∀ r : P'.functionField, e (β'.functionFieldMap r) =
      (j'.functionFieldAlgEquivOfIsOpenImmersion hj' (FractionRing (MvPolynomial (Fin 2) E))) r)
    (w : MvPolynomial (Fin 2) E) (S : Finset (MvPolynomial (Fin 2) E))
    (hOrbit : ∀ q, q ∈ S ↔ ∃ σ : E ≃ₐ[F] E,
      MvPolynomial.map σ.toAlgHom.toRingHom w = q)
    (p : MvPolynomial (Fin 2) F) (hp : Irreducible p)
    (hFac : ∀ q ∈ S, Irreducible q)
    (hProd : Associated (MvPolynomial.map (algebraMap F E) p) (∏ q ∈ S, q)) :
    ∀ (η : CodimensionOnePoint X) (ξ : CodimensionOnePoint X'),
      g (ξ : X') = (η : X) →
      X'.ord (e.symm (algebraMap (MvPolynomial (Fin 2) E)
        (FractionRing (MvPolynomial (Fin 2) E)) (MvPolynomial.map (algebraMap F E) p))) (ξ : X') =
      (S.card : ℤ) * X'.ord (e.symm (algebraMap (MvPolynomial (Fin 2) E)
        (FractionRing (MvPolynomial (Fin 2) E)) w)) (ξ : X') := by
  intro η ξ hξ
  have hEqual := NativeOriginalGaloisOrbitPrimeOrder.actual_native_same_original_galois_orbit_prime_order
    ρ g HP HX β β' hβ hβGround j j' hj' hChart e hRead w S hOrbit η ξ hξ
  have hp0 : MvPolynomial.map (algebraMap F E) p ≠ 0 := by
    intro h
    exact hp.ne_zero ((MvPolynomial.map_injective (algebraMap F E) (algebraMap F E).injective)
      (h.trans (map_zero (MvPolynomial.map (algebraMap F E))).symm))
  exact associated_polynomial_product_order e (MvPolynomial.map (algebraMap F E) p) w S hp0
    (fun q hq => (hFac q hq).ne_zero) hProd (ξ : X') hEqual

end
end EPI.NativeOriginalGaloisProductPrimeOrder
