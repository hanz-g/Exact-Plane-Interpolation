import EPINativeScalarFieldAutomorphism
import EPINativeScalarPrimePullback
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

/-! Every actual original reduced scalar-prime closure has a
unique lift. The actual Cartesian field automorphism fixes that
same prime and hence its rational valuation. No assumed valuation
invariance or independently chosen prime is used. -/
namespace EPI.NativeScalarGaloisPrimeOrder
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_scalar_galois_prime_order
    {k L : Type u} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    {X X' : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral X'] [IsLocallyNoetherian X']
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ x : X', UniqueFactorizationMonoid (X'.presheaf.stalk x)]
    (π : X ⟶ Spec (CommRingCat.of k)) (π' : X' ⟶ Spec (CommRingCat.of L))
    (g : X' ⟶ X)
    (H : IsPullback g π' π (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (σ : L ≃ₐ[k] L) :
    ∃ e : X' ≅ X',
      e.hom ≫ g = g ∧
      e.hom ≫ π' = π' ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
      (∀ η : CodimensionOnePoint X, ∀ ξ : CodimensionOnePoint X',
        g (ξ : X') = (η : X) →
        e.hom (ξ : X') = (ξ : X') ∧
        ∀ f : X'.functionField,
          X'.ord (e.hom.functionFieldMap f) (ξ : X') = X'.ord f (ξ : X')) := by
  obtain ⟨e,hProj,_,hGround,_,_⟩ :=
    NativeScalarFieldAutomorphism.actual_native_cartesian_field_automorphism π π' g H σ
  refine ⟨e,hProj,hGround,?_⟩
  intro η ξ hξ
  obtain ⟨_,ζ,_,_,_,_,_,_,hUnique⟩ :=
    NativeScalarPrimePullback.actual_native_scalar_prime_pullback π π' g H η
  let _ : IsNormalScheme X' := IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  have hco : coheight (e.hom (ξ : X')) = 1 :=
    (coheight_eq_of_isOpenImmersion e.hom).trans ξ.property
  let ξ' : CodimensionOnePoint X' := ⟨e.hom (ξ : X'),hco⟩
  have hProj' : g (ξ' : X') = (η : X) :=
    (congrArg (fun f : X' ⟶ X => f (ξ : X')) hProj).trans hξ
  have hFix : e.hom (ξ : X') = (ξ : X') :=
    congrArg Subtype.val (((hUnique ξ').mp hProj').trans ((hUnique ξ).mp hξ).symm)
  refine ⟨hFix,?_⟩
  intro f
  exact (TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap e.hom f (ξ : X')).trans
    (congrArg (X'.ord f) hFix)

end
end EPI.NativeScalarGaloisPrimeOrder
