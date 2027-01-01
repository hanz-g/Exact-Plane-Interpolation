import EPINativeScalarFactorMember
import EPINativeScalarTowerPolynomialOrder
import EPINativeOriginalGaloisOrbitPrimeOrder

/-! The actual Galois factor orders along the same original reduced
prime pass through the actual E-to-M scalar tower. Together with the
actual full affine-prime order data, they produce the integral prime
member and each factor's literal coefficient vector in one fixed
complete originalized scalar basis. No factor is assumed to be a
section of the descended line. -/
namespace EPI.NativeGaloisScalarFactorMembers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry SchemeWeilDivisor Scheme.CartierDivisor
open AlgebraicGeometry.Scheme.Modules
open EPI.NativeCartierRationalSectionBasis
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
private abbrev B (L : Type u) [Field L] := MvPolynomial (Fin 2) L
private abbrev Fr (L : Type u) [Field L] := FractionRing (B L)

theorem actual_native_galois_scalar_factor_members
    {k F E M : Type u} [Field k] [IsAlgClosed k] [Field F] [Field E] [Field M]
    [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
    [Algebra E M] [Algebra k M]
    {P PE PM X XE XM : Scheme.{u}}
    [IsIntegral PE] [IsIntegral PM] [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral XE] [IsLocallyNoetherian XE] [IsIntegral XM] [IsNoetherian XM]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ x : XE, UniqueFactorizationMonoid (XE.presheaf.stalk x)]
    [∀ x : XM, UniqueFactorizationMonoid (XM.presheaf.stalk x)]
    [P.Over (Spec (CommRingCat.of k))] [PE.Over (Spec (CommRingCat.of E))]
    [PM.Over (Spec (CommRingCat.of M))]
    [X.Over (Spec (CommRingCat.of k))] [XE.Over (Spec (CommRingCat.of E))]
    [XM.Over (Spec (CommRingCat.of M))] [Nonempty (⊤ : XM.Opens)]
    (gE : XE ⟶ X) (gM : XM ⟶ X) (h : XM ⟶ XE)
    (HE : IsPullback gE (XE ↘ Spec (CommRingCat.of E)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k E))))
    (HM : IsPullback gM (XM ↘ Spec (CommRingCat.of M)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k M))))
    (Hh : IsPullback h (XM ↘ Spec (CommRingCat.of M)) (XE ↘ Spec (CommRingCat.of E))
      (Spec.map (CommRingCat.ofHom (algebraMap E M))))
    (hComp : h ≫ gE = gM)
    (ρE : PE ⟶ P) (ρEM : PM ⟶ PE)
    (HPE : IsPullback ρE (PE ↘ Spec (CommRingCat.of E)) (P ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k E))))
    (β : X ⟶ P) (βE : XE ⟶ PE) [IsDominant βE] (βM : XM ⟶ PM) [IsDominant βM]
    (hβE : gE ≫ β = βE ≫ ρE) (hβEM : h ≫ βE = βM ≫ ρEM)
    (hβGroundE : βE ≫ (PE ↘ Spec (CommRingCat.of E)) = (XE ↘ Spec (CommRingCat.of E)))
    (j : Spec (CommRingCat.of (B k)) ⟶ P)
    (jE : Spec (CommRingCat.of (B E)) ⟶ PE) (jM : Spec (CommRingCat.of (B M)) ⟶ PM)
    [IsOpenImmersion jE] [IsDominant jE] [IsOpenImmersion jM] [IsDominant jM]
    (hjE : jE ≫ (PE ↘ Spec (CommRingCat.of E)) =
      Spec.map (CommRingCat.ofHom (algebraMap E (B E))))
    (hjM : jM ≫ (PM ↘ Spec (CommRingCat.of M)) =
      Spec.map (CommRingCat.ofHom (algebraMap M (B M))))
    (hChartE : jE ≫ ρE = Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k E))) ≫ j)
    (hChartEM : jM ≫ ρEM = Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap E M))) ≫ jE)
    (eE : XE.functionField ≃ₐ[E] Fr E) (eM : XM.functionField ≃ₐ[M] Fr M)
    (hReadE : ∀ a : PE.functionField, eE (βE.functionFieldMap a) =
      (jE.functionFieldAlgEquivOfIsOpenImmersion hjE (Fr E)) a)
    (hReadM : ∀ a : PM.functionField, eM (βM.functionFieldMap a) =
      (jM.functionFieldAlgEquivOfIsOpenImmersion hjM (Fr M)) a)
    (p : CodimensionOnePoint X → CodimensionOnePoint XM)
    (hP : ∀ η : CodimensionOnePoint X, gM (p η : XM) = (η : X))
    (hInj : Function.Injective p)
    (hRange : ∀ ζ : CodimensionOnePoint XM, gM (ζ : XM) ≠ genericPoint X ↔ ζ ∈ Set.range p)
    (U : X.Opens) [Nonempty U] (C : SchemeWeilDivisor X)
    (hC : ∀ η : CodimensionOnePoint X, (η : X) ∈ U → WeilDivisor.coeff C η = 0)
    (w : B E) (S : Finset (B E))
    (hOrbit : ∀ q, q ∈ S ↔ ∃ σ : E ≃ₐ[F] E, MvPolynomial.map σ.toAlgHom.toRingHom w = q)
    (hCoeffE : ∀ (η : CodimensionOnePoint X) (ξ : CodimensionOnePoint XE),
      gE (ξ : XE) = (η : X) →
      WeilDivisor.coeff C η = -XE.ord (eE.symm (algebraMap (B E) (Fr E) w)) (ξ : XE))
    (hAbs : ∀ q ∈ S, Irreducible (MvPolynomial.map (algebraMap E M) q))
    (hAffine : ∀ q : B M, Irreducible q →
      ∃ z : CodimensionOnePoint XM,
        gM (z : XM) ∈ U ∧ XM.ord (eM.symm (algebraMap (B M) (Fr M) q)) (z : XM) = 1 ∧
        ∀ ζ : CodimensionOnePoint XM, gM (ζ : XM) ∈ U → ζ ≠ z →
          XM.ord (eM.symm (algebraMap (B M) (Fr M) q)) (ζ : XM) = 0)
    {m : ℕ} (c : Fin m → B k)
    (hSpan : ∀ t : Γ((equivCartierDivisorOfUniqueFactorizationMonoid
        (WeilDivisor.pushforward p C)).sheaf,⊤), ∃ a : Fin m → M,
      eM (nativeCartierRationalRead M (equivCartierDivisorOfUniqueFactorizationMonoid
        (WeilDivisor.pushforward p C)) t) =
      algebraMap (B M) (Fr M) (∑ i, a i • MvPolynomial.map (algebraMap k M) (c i))) :
    let W := WeilDivisor.pushforward p C
    ∀ q ∈ S, ∃ z : CodimensionOnePoint XM, ∃ a : XM.functionFieldˣ,
      (a : XM.functionField) = eM.symm (algebraMap (B M) (Fr M) (MvPolynomial.map (algebraMap E M) q)) ∧
      W + (WeilDivisor.OrderSystem.ofScheme XM).principalDivisor (Additive.ofMul a) =
        WeilDivisor.ofPoint z ∧
      weilToLineBundleClassHom XM W = Additive.ofMul (LineBundleClass.primeDivisorClass z) ∧
      ∃ d : Fin m → M, MvPolynomial.map (algebraMap E M) q =
        ∑ i, d i • MvPolynomial.map (algebraMap k M) (c i) := by
  intro W q hq
  let Q := MvPolynomial.map (algebraMap E M) q
  let f : XM.functionField := eM.symm (algebraMap (B M) (Fr M) Q)
  have hQ : Irreducible Q := hAbs q hq
  have hf : f ≠ 0 := (map_ne_zero_iff eM.symm eM.symm.injective).mpr
    ((map_ne_zero_iff (algebraMap (B M) (Fr M)) (IsFractionRing.injective (B M) (Fr M))).mpr hQ.ne_zero)
  have hAt (η : CodimensionOnePoint X) :
      WeilDivisor.coeff C η = -XM.ord f (p η : XM) := by
    obtain ⟨_,ξ,_,hξ,_,_,_,_,_⟩ :=
      NativeScalarPrimePullback.actual_native_scalar_prime_pullback
        (X ↘ Spec (CommRingCat.of k)) (XE ↘ Spec (CommRingCat.of E)) gE HE η
    obtain ⟨_,hOrder⟩ := NativeScalarTowerPolynomialOrder.actual_native_scalar_tower_polynomial_order
      (X ↘ Spec (CommRingCat.of k)) gE gM h HE HM Hh hComp
      ρEM βE βM hβEM jE jM hjE hjM hChartEM eE eM hReadE hReadM η ξ (p η) hξ (hP η)
    have hG := NativeOriginalGaloisOrbitPrimeOrder.actual_native_same_original_galois_orbit_prime_order
      ρE gE HPE HE β βE hβE hβGroundE j jE hjE hChartE eE hReadE w S hOrbit η ξ hξ q hq
    exact (hCoeffE η ξ hξ).trans (congrArg Neg.neg ((hOrder q).trans hG).symm)
  obtain ⟨z,hz,hOrd,hOther⟩ := hAffine Q hQ
  obtain ⟨a,ha,hEq,hClass,t,ht⟩ := NativeScalarFactorMember.actual_native_scalar_factor_member
    M gM p hP hInj hRange U C hC f hf (fun η _ => hAt η) z hz hOrd hOther
  obtain ⟨d,hd⟩ := hSpan t
  have hRead : eM (nativeCartierRationalRead M
      (equivCartierDivisorOfUniqueFactorizationMonoid W) t) = algebraMap (B M) (Fr M) Q :=
    (congrArg eM ht).trans (eM.apply_symm_apply _)
  refine ⟨z,a,ha,hEq,hClass,d,?_⟩
  exact (IsFractionRing.injective (B M) (Fr M)) (hRead.symm.trans hd)

end
end EPI.NativeGaloisScalarFactorMembers
