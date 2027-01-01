import EPINativeScalarPrimeTower
import EPINativeScalarPrimeOrder

/-! Multiplicity-one order preservation through a second scalar field
extension, with both primes obtained from the same original prime.
The intermediate field can be the rational parameter field k(t).
The genuine prime class and the order of every rational function
are transported on the identical reduced closure. -/
namespace EPI.NativeScalarPrimeTowerOrder
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_scalar_prime_tower_order
    {k L M : Type u} [Field k] [IsAlgClosed k] [Field L] [Field M]
    [Algebra k L] [Algebra k M] [Algebra L M]
    {X XL XM : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral XL] [IsLocallyNoetherian XL]
    [IsIntegral XM] [IsLocallyNoetherian XM]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ x : XL, UniqueFactorizationMonoid (XL.presheaf.stalk x)]
    [∀ x : XM, UniqueFactorizationMonoid (XM.presheaf.stalk x)]
    (π : X ⟶ Spec (CommRingCat.of k))
    (πL : XL ⟶ Spec (CommRingCat.of L)) (πM : XM ⟶ Spec (CommRingCat.of M))
    (gL : XL ⟶ X) (gM : XM ⟶ X) (h : XM ⟶ XL)
    (HL : IsPullback gL πL π (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (HM : IsPullback gM πM π (Spec.map (CommRingCat.ofHom (algebraMap k M))))
    (Hh : IsPullback h πM πL (Spec.map (CommRingCat.ofHom (algebraMap L M))))
    (hComp : h ≫ gL = gM)
    (η : CodimensionOnePoint X) (ξL : CodimensionOnePoint XL) (ξM : CodimensionOnePoint XM)
    (hL : gL (ξL : XL) = (η : X)) (hM : gM (ξM : XM) = (η : X)) :
    let _ : Flat h := MorphismProperty.of_isPullback Hh.flip inferInstance
    let _ : IsDominant h := isDominant_iff_genericPoint_eq.mpr h.genericPoint_eq_of_flat
    h (ξM : XM) = (ξL : XL) ∧
      (vanishingIdeal (X:=XL) ⟨closure {(ξL : XL)},isClosed_closure⟩).comap h =
        vanishingIdeal (X:=XM) ⟨closure {(ξM : XM)},isClosed_closure⟩ ∧
      LineBundleClass.pullback h (primeDivisorClass ξL) = primeDivisorClass ξM ∧
      (∀ f : XL.functionField, XM.ord (h.functionFieldMap.hom f) (ξM : XM) =
        XL.ord f (ξL : XL)) := by
  intro hFlat hDom
  let _ : Flat h := hFlat
  let _ : IsDominant h := hDom
  obtain ⟨hProj,hIdeal,hMax,hClass⟩ :=
    NativeScalarPrimeTower.actual_native_scalar_prime_tower
      π πL πM gL gM h HL HM Hh hComp η ξL ξM hL hM
  let _ : IsNormalScheme XL := IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  let _ : IsNormalScheme XM := IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  have hcodim : Order.coheight (h (ξM : XM)) = 1 := hProj.symm ▸ ξL.property
  refine ⟨hProj,hIdeal,hClass,?_⟩
  intro f
  exact (NativeScalarPrimeOrder.actual_native_prime_order_of_maximalIdeal_map
    h (ξM : XM) ξM.property hcodim hMax f).trans (congrArg (XL.ord f) hProj)

end
end EPI.NativeScalarPrimeTowerOrder
