import EPINativeScalarTowerPolynomialOrder
import EPINativeOriginalGaloisProductPrimeOrder

/-! Actual signed divisor descent of the generic moving factor.
The true generic polynomial order over the intermediate rate field
is transported at each actual reduced original scalar prime. The
same native finite Galois factor orbit then supplies a literal
divisibility at every original Weil coefficient. The quotient is
constructed as a genuinely finitely supported signed divisor;
its class power recovers the actual original moving class.
No effectivity of the descended divisor is assumed. -/
namespace EPI.NativeGaloisSignedDivisorDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry
open Scheme.CartierDivisor (weilToLineBundleClassHom)
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
private abbrev B (L : Type u) [Field L] := MvPolynomial (Fin 2) L
private abbrev F (L : Type u) [Field L] := FractionRing (B L)

/-- The shifted original moving divisor has a literal signed
divisor quotient by the number of actual conjugate factors. On
each original divisor that quotient is the negative order of the
actual factor in the same native affine coordinates. -/
theorem actual_native_galois_signed_divisor_descent
    {k L E : Type u} [Field k] [IsAlgClosed k] [Field L] [Field E]
    [Algebra k L] [Algebra L E] [Algebra k E] [IsScalarTower k L E]
    {P PL PE X XL XE : Scheme.{u}}
    [IsIntegral PL] [IsIntegral PE] [IsIntegral X] [IsNoetherian X]
    [IsIntegral XL] [IsLocallyNoetherian XL] [IsIntegral XE] [IsLocallyNoetherian XE]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ x : XL, UniqueFactorizationMonoid (XL.presheaf.stalk x)]
    [∀ x : XE, UniqueFactorizationMonoid (XE.presheaf.stalk x)]
    [P.Over (Spec (CommRingCat.of k))] [PL.Over (Spec (CommRingCat.of L))]
    [PE.Over (Spec (CommRingCat.of E))]
    [X.Over (Spec (CommRingCat.of k))] [XL.Over (Spec (CommRingCat.of L))]
    [XE.Over (Spec (CommRingCat.of E))]
    (gL : XL ⟶ X) (gE : XE ⟶ X) (h : XE ⟶ XL)
    (HL : IsPullback gL (XL ↘ Spec (CommRingCat.of L)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (HE : IsPullback gE (XE ↘ Spec (CommRingCat.of E)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k E))))
    (Hh : IsPullback h (XE ↘ Spec (CommRingCat.of E)) (XL ↘ Spec (CommRingCat.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L E))))
    (hComp : h ≫ gL = gE)
    (ρE : PE ⟶ P) (ρLE : PE ⟶ PL)
    (HPE : IsPullback ρE (PE ↘ Spec (CommRingCat.of E)) (P ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k E))))
    (β : X ⟶ P) (βL : XL ⟶ PL) [IsDominant βL] (βE : XE ⟶ PE) [IsDominant βE]
    (hβE : gE ≫ β = βE ≫ ρE)
    (hβLE : h ≫ βL = βE ≫ ρLE)
    (hβGroundE : βE ≫ (PE ↘ Spec (CommRingCat.of E)) = (XE ↘ Spec (CommRingCat.of E)))
    (j : Spec (CommRingCat.of (B k)) ⟶ P)
    (jL : Spec (CommRingCat.of (B L)) ⟶ PL) (jE : Spec (CommRingCat.of (B E)) ⟶ PE)
    [IsOpenImmersion jL] [IsDominant jL] [IsOpenImmersion jE] [IsDominant jE]
    (hjL : jL ≫ (PL ↘ Spec (CommRingCat.of L)) =
      Spec.map (CommRingCat.ofHom (algebraMap L (B L))))
    (hjE : jE ≫ (PE ↘ Spec (CommRingCat.of E)) =
      Spec.map (CommRingCat.ofHom (algebraMap E (B E))))
    (hChartE : jE ≫ ρE = Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k E))) ≫ j)
    (hChartLE : jE ≫ ρLE = Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap L E))) ≫ jL)
    (eL : XL.functionField ≃ₐ[L] F L) (eE : XE.functionField ≃ₐ[E] F E)
    (hReadL : ∀ a : PL.functionField, eL (βL.functionFieldMap a) =
      (jL.functionFieldAlgEquivOfIsOpenImmersion hjL (F L)) a)
    (hReadE : ∀ a : PE.functionField, eE (βE.functionFieldMap a) =
      (jE.functionFieldAlgEquivOfIsOpenImmersion hjE (F E)) a)
    (D : SchemeWeilDivisor X) (scale : X.functionFieldˣ)
    (p : B L) (hp : Irreducible p) (w : B E) (S : Finset (B E))
    (hS : S.Nonempty)
    (hOrbit : ∀ q, q ∈ S ↔ ∃ σ : E ≃ₐ[L] E, MvPolynomial.map σ.toAlgHom.toRingHom w = q)
    (hFac : ∀ q ∈ S, Irreducible q)
    (hProd : Associated (MvPolynomial.map (algebraMap L E) p) (∏ q ∈ S, q))
    (hGen : ∀ (η : CodimensionOnePoint X) (ξL : CodimensionOnePoint XL),
      gL (ξL : XL) = (η : X) →
      XL.ord (eL.symm (algebraMap (B L) (F L) p)) (ξL : XL) =
        -WeilDivisor.coeff (D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
          (Additive.ofMul scale)) η) :
    let A := D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul scale)
    ∃ C : SchemeWeilDivisor X,
      A = (S.card : ℤ) • C ∧
      (∀ η : CodimensionOnePoint X, WeilDivisor.coeff A η = 0 → WeilDivisor.coeff C η = 0) ∧
      (∀ (η : CodimensionOnePoint X) (ξE : CodimensionOnePoint XE),
        gE (ξE : XE) = (η : X) →
        WeilDivisor.coeff C η = -XE.ord (eE.symm (algebraMap (B E) (F E) w)) (ξE : XE)) ∧
      weilToLineBundleClassHom X D = (S.card : ℤ) • weilToLineBundleClassHom X C := by
  classical
  intro A
  have hr : (S.card : ℤ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hS).ne'
  have hAt (η : CodimensionOnePoint X) (ξE : CodimensionOnePoint XE)
      (hξE : gE (ξE : XE) = (η : X)) :
      WeilDivisor.coeff A η =
        (S.card : ℤ) * (-XE.ord (eE.symm (algebraMap (B E) (F E) w)) (ξE : XE)) := by
    obtain ⟨_,ξL,_,hξL,_,_,_,_,_⟩ :=
      NativeScalarPrimePullback.actual_native_scalar_prime_pullback
        (X ↘ Spec (CommRingCat.of k)) (XL ↘ Spec (CommRingCat.of L)) gL HL η
    obtain ⟨_,hOrder⟩ :=
      NativeScalarTowerPolynomialOrder.actual_native_scalar_tower_polynomial_order
        (X ↘ Spec (CommRingCat.of k)) gL gE h HL HE Hh hComp
        ρLE βL βE hβLE jL jE hjL hjE hChartLE eL eE hReadL hReadE η ξL ξE hξL hξE
    have hNE : XE.ord (eE.symm (algebraMap (B E) (F E) (MvPolynomial.map (algebraMap L E) p)))
        (ξE : XE) = -WeilDivisor.coeff A η :=
      (hOrder p).trans (hGen η ξL hξL)
    have hG := NativeOriginalGaloisProductPrimeOrder.actual_native_same_original_galois_product_prime_order
      ρE gE HPE HE β βE hβE hβGroundE j jE hjE hChartE eE hReadE
      w S hOrbit p hp hFac hProd η ξE hξE
    calc
      _ = -(-WeilDivisor.coeff A η) := (neg_neg _).symm
      _ = -((S.card : ℤ) * XE.ord (eE.symm (algebraMap (B E) (F E) w)) (ξE : XE)) :=
        congrArg (fun a : ℤ => -a) (hNE.symm.trans hG)
      _ = _ := (mul_neg _ _).symm
  let C : SchemeWeilDivisor X := Finsupp.mapRange (fun a : ℤ => a / (S.card : ℤ)) (by simp) A
  have hCoeff (η : CodimensionOnePoint X) :
      WeilDivisor.coeff C η = WeilDivisor.coeff A η / (S.card : ℤ) := by
    change (Finsupp.mapRange (fun a : ℤ => a / (S.card : ℤ)) _ A) η = A η / (S.card : ℤ)
    exact Finsupp.mapRange_apply
  have hC (η : CodimensionOnePoint X) (ξE : CodimensionOnePoint XE)
      (hξE : gE (ξE : XE) = (η : X)) :
      WeilDivisor.coeff C η = -XE.ord (eE.symm (algebraMap (B E) (F E) w)) (ξE : XE) := by
    rw [hCoeff,hAt η ξE hξE,Int.mul_ediv_cancel_left _ hr]
  have hA : A = (S.card : ℤ) • C := by
    apply WeilDivisor.ext
    intro η
    obtain ⟨_,ξE,_,hξE,_,_,_,_,_⟩ :=
      NativeScalarPrimePullback.actual_native_scalar_prime_pullback
        (X ↘ Spec (CommRingCat.of k)) (XE ↘ Spec (CommRingCat.of E)) gE HE η
    rw [WeilDivisor.coeff_zsmul,hC η ξE hξE]
    exact hAt η ξE hξE
  have hClass : weilToLineBundleClassHom X A = weilToLineBundleClassHom X D := by
    change weilToLineBundleClassHom X
      (D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul scale)) = _
    rw [map_sub,Scheme.CartierDivisor.weilToLineBundleClassHom_principalDivisor,sub_zero]
  refine ⟨C,hA,?_,hC,?_⟩
  · intro η h0
    rw [hCoeff,h0,Int.zero_ediv]
  · rw [← hClass,hA,map_zsmul]

end
end EPI.NativeGaloisSignedDivisorDescent
