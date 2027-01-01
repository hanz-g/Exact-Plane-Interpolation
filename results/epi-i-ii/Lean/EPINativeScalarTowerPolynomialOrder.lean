import EPINativeScalarPrimeTowerOrder
import EPINativeAffineCoordinateNaturality

/-! Native polynomial orders along successive scalar fields on the
SAME marked scalar geometry. The reduced prime is over the same
original prime downstairs; the polynomial coordinates are the
actual literal coefficient map through the same affine blowdown
readbacks. In particular the intermediate rate field need not be
algebraically closed. -/
namespace EPI.NativeScalarTowerPolynomialOrder
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
private abbrev B (L : Type u) [Field L] := MvPolynomial (Fin 2) L
private abbrev F (L : Type u) [Field L] := FractionRing (B L)

/-- A literal polynomial's order is unchanged at the actual same
original reduced prime, through the true scalar tower. -/
theorem actual_native_scalar_tower_polynomial_order
    {k L M : Type u} [Field k] [IsAlgClosed k] [Field L] [Field M]
    [Algebra k L] [Algebra k M] [Algebra L M]
    {X XL XM PL PM : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral XL] [IsLocallyNoetherian XL]
    [IsIntegral XM] [IsLocallyNoetherian XM]
    [IsIntegral PL] [IsIntegral PM]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ x : XL, UniqueFactorizationMonoid (XL.presheaf.stalk x)]
    [∀ x : XM, UniqueFactorizationMonoid (XM.presheaf.stalk x)]
    [PL.Over (Spec (CommRingCat.of L))] [PM.Over (Spec (CommRingCat.of M))]
    [XL.Over (Spec (CommRingCat.of L))] [XM.Over (Spec (CommRingCat.of M))]
    (π : X ⟶ Spec (CommRingCat.of k))
    (gL : XL ⟶ X) (gM : XM ⟶ X) (h : XM ⟶ XL)
    (HL : IsPullback gL (XL ↘ Spec (CommRingCat.of L)) π
      (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (HM : IsPullback gM (XM ↘ Spec (CommRingCat.of M)) π
      (Spec.map (CommRingCat.ofHom (algebraMap k M))))
    (Hh : IsPullback h (XM ↘ Spec (CommRingCat.of M)) (XL ↘ Spec (CommRingCat.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L M))))
    (hComp : h ≫ gL = gM)
    (ρ : PM ⟶ PL) (βL : XL ⟶ PL) [IsDominant βL] (βM : XM ⟶ PM) [IsDominant βM]
    (hβ : h ≫ βL = βM ≫ ρ)
    (jL : Spec (CommRingCat.of (B L)) ⟶ PL) (jM : Spec (CommRingCat.of (B M)) ⟶ PM)
    [IsOpenImmersion jL] [IsDominant jL] [IsOpenImmersion jM] [IsDominant jM]
    (hjL : jL ≫ (PL ↘ Spec (CommRingCat.of L)) =
      Spec.map (CommRingCat.ofHom (algebraMap L (B L))))
    (hjM : jM ≫ (PM ↘ Spec (CommRingCat.of M)) =
      Spec.map (CommRingCat.ofHom (algebraMap M (B M))))
    (hChart : jM ≫ ρ = Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap L M))) ≫ jL)
    (eL : XL.functionField ≃ₐ[L] F L) (eM : XM.functionField ≃ₐ[M] F M)
    (hReadL : ∀ a : PL.functionField, eL (βL.functionFieldMap a) =
      (jL.functionFieldAlgEquivOfIsOpenImmersion hjL (F L)) a)
    (hReadM : ∀ a : PM.functionField, eM (βM.functionFieldMap a) =
      (jM.functionFieldAlgEquivOfIsOpenImmersion hjM (F M)) a)
    (η : CodimensionOnePoint X) (ξL : CodimensionOnePoint XL) (ξM : CodimensionOnePoint XM)
    (hL : gL (ξL : XL) = (η : X)) (hM : gM (ξM : XM) = (η : X)) :
    h (ξM : XM) = (ξL : XL) ∧
    ∀ a : B L,
      XM.ord (eM.symm (algebraMap (B M) (F M) (MvPolynomial.map (algebraMap L M) a))) (ξM : XM) =
        XL.ord (eL.symm (algebraMap (B L) (F L) a)) (ξL : XL) := by
  let _ : Flat h := MorphismProperty.of_isPullback Hh.flip inferInstance
  let _ : IsDominant h := isDominant_iff_genericPoint_eq.mpr h.genericPoint_eq_of_flat
  obtain ⟨hProj,_,_,hOrd⟩ :=
    NativeScalarPrimeTowerOrder.actual_native_scalar_prime_tower_order
      π (XL ↘ Spec (CommRingCat.of L)) (XM ↘ Spec (CommRingCat.of M))
      gL gM h HL HM Hh hComp η ξL ξM hL hM
  let μ : B L →+* B M := MvPolynomial.map (algebraMap L M)
  let _ : IsDominant (Spec.map (CommRingCat.ofHom μ)) := by
    constructor
    change DenseRange (PrimeSpectrum.comap μ)
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical μ).mpr
    rw [(RingHom.injective_iff_ker_eq_bot μ).mp
      (MvPolynomial.map_injective (algebraMap L M) (algebraMap L M).injective)]
    exact bot_le
  let _ : IsDominant (jM ≫ ρ) :=
    hChart.symm ▸ inferInstanceAs (IsDominant (Spec.map (CommRingCat.ofHom μ) ≫ jL))
  let _ : IsDominant ρ := IsDominant.of_comp jM ρ
  refine ⟨hProj,?_⟩
  intro a
  have hRead := NativeAffineCoordinateNaturality.actual_native_blowdown_affine_fraction_naturality
    jL jM hjL hjM ρ μ hChart βL βM h hβ eL eM hReadL hReadM a
  have he := hOrd (eL.symm (algebraMap (B L) (F L) a))
  exact (congrArg (fun t : XM.functionField => XM.ord t (ξM : XM)) hRead.symm).trans he

end
end EPI.NativeScalarTowerPolynomialOrder
