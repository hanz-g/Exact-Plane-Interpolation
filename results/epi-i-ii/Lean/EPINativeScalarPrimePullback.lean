import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.RingTheory.TensorProduct.IsDomain
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.GenericPoint
import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-! Over an algebraically closed field the actual inverse image of
an original reduced prime divisor under a field extension remains
an integral Cartier prime. Its actual generic point lies over the
original point, no other codimension-one point lies over that point,
its stalk maximal ideal is extended with multiplicity one, and its
prime line class is the genuine pulled-back original line class. -/
namespace EPI.NativeScalarPrimePullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open Scheme.IdealSheafData
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

private theorem scalar_map_geometricallyIntegral (k L : Type u)
    [Field k] [IsAlgClosed k] [Field L] [Algebra k L] :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro M _ _
  let _ : IsDomain (L ⊗[k] M) := TauCeti.isDomain_tensorProduct_of_isAlgClosed L M
  let _ : IsIntegral (Spec (CommRingCat.of (L ⊗[k] M))) := inferInstance
  exact IsIntegral.of_isIso (pullbackSpecIso k L M).inv

/-- The actual scalar projection is geometrically integral, and the
same integral locally Noetherian source remains integral under any
field extension of an algebraically closed field. -/
theorem actual_native_integral_scalar_basechange
    {k L : Type u} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    {X X' : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (π : X ⟶ Spec (CommRingCat.of k)) (π' : X' ⟶ Spec (CommRingCat.of L))
    (g : X' ⟶ X)
    (H : IsPullback g π' π (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :
    GeometricallyIntegral g ∧ IsIntegral X' := by
  let _ : GeometricallyIntegral g := MorphismProperty.of_isPullback H.flip
    (scalar_map_geometricallyIntegral k L)
  let _ : Flat g := MorphismProperty.of_isPullback H.flip inferInstance
  let _ : UniversallyOpen g := MorphismProperty.of_isPullback H.flip inferInstance
  exact ⟨inferInstance, GeometricallyIntegral.isIntegral_of_isLocallyNoetherian g⟩

theorem actual_native_scalar_prime_pullback
    {k L : Type u} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    {X X' : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral X'] [IsLocallyNoetherian X']
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ x : X', UniqueFactorizationMonoid (X'.presheaf.stalk x)]
    (π : X ⟶ Spec (CommRingCat.of k)) (π' : X' ⟶ Spec (CommRingCat.of L))
    (g : X' ⟶ X)
    (H : IsPullback g π' π (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (η : CodimensionOnePoint X) :
    let I : X.IdealSheafData := vanishingIdeal ⟨closure {(η : X)},isClosed_closure⟩
    let J := I.comap g
    ∃ hInt : IsIntegral J.subscheme,
      let _ : IsIntegral J.subscheme := hInt
      ∃ ξ : CodimensionOnePoint X',
        (ξ : X') = J.subschemeι (genericPoint J.subscheme) ∧
        g (ξ : X') = (η : X) ∧
        J = vanishingIdeal ⟨closure {(ξ : X')},isClosed_closure⟩ ∧
        J.IsEffectiveCartier ∧
        (IsLocalRing.maximalIdeal (X.presheaf.stalk (g (ξ : X')))).map
          (g.stalkMap (ξ : X')).hom =
          IsLocalRing.maximalIdeal (X'.presheaf.stalk (ξ : X')) ∧
        LineBundleClass.pullback g (primeDivisorClass η) = primeDivisorClass ξ ∧
        (∀ z : CodimensionOnePoint X', g (z : X') = (η : X) ↔ z = ξ) := by
  intro I J
  let h : J.subscheme ⟶ I.subscheme := subschemeMap J I g (I.le_map_comap g)
  let _ : IsIntegral I.subscheme := inferInstanceAs
    (IsIntegral (vanishingIdeal (X:=X) ⟨closure {(η : X)},isClosed_closure⟩).subscheme)
  let _ : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have HI : IsPullback h (J.subschemeι ≫ π') (I.subschemeι ≫ π)
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
    I.isPullback_subschemeMap_comap π H
  obtain ⟨hGeom,hInt⟩ := actual_native_integral_scalar_basechange
    (I.subschemeι ≫ π) (J.subschemeι ≫ π') h HI
  let _ : GeometricallyIntegral h := hGeom
  let _ : IsIntegral J.subscheme := hInt
  let _ : Flat g := MorphismProperty.of_isPullback H.flip inferInstance
  have hI : I.IsEffectiveCartier := isEffectiveCartier_vanishingIdeal_closure_singleton η.property
  have hJ : J.IsEffectiveCartier := hI.comap g
  let ξ : CodimensionOnePoint X' :=
    ⟨J.subschemeι (genericPoint J.subscheme),hJ.coheight_subschemeι_genericPoint⟩
  have hEq : J = vanishingIdeal ⟨closure {(ξ : X')},isClosed_closure⟩ :=
    J.vanishingIdeal_closure_subschemeι_genericPoint.symm
  have hπ : g (ξ : X') = (η : X) := by
    have hc : h ≫ I.subschemeι = J.subschemeι ≫ g :=
      subschemeMap_subschemeι J I g (I.le_map_comap g)
    calc
      _ = I.subschemeι (h (genericPoint J.subscheme)) :=
        (congrArg (fun f : J.subscheme ⟶ X => f (genericPoint J.subscheme)) hc).symm
      _ = I.subschemeι (genericPoint I.subscheme) :=
        congrArg I.subschemeι h.genericPoint_eq_of_isDominant
      _ = _ := subschemeι_genericPoint_vanishingIdeal_closure_singleton (η : X)
  have hOld : I.stalkIdeal (g (ξ : X')) =
      IsLocalRing.maximalIdeal (X.presheaf.stalk (g (ξ : X'))) :=
    hπ.symm ▸ (show I.stalkIdeal (η : X) =
      IsLocalRing.maximalIdeal (X.presheaf.stalk (η : X)) from
        stalkIdeal_vanishingIdeal_closure_singleton_self (η : X))
  have hMax : (IsLocalRing.maximalIdeal (X.presheaf.stalk (g (ξ : X')))).map
      (g.stalkMap (ξ : X')).hom = IsLocalRing.maximalIdeal (X'.presheaf.stalk (ξ : X')) := by
    calc
      _ = (I.stalkIdeal (g (ξ : X'))).map (g.stalkMap (ξ : X')).hom :=
        congrArg (Ideal.map (g.stalkMap (ξ : X')).hom) hOld.symm
      _ = J.stalkIdeal (ξ : X') := (stalkIdeal_comap I g (ξ : X')).symm
      _ = _ := J.stalkIdeal_subschemeι_genericPoint
  have hClass : LineBundleClass.pullback g (primeDivisorClass η) = primeDivisorClass ξ := by
    have hC : primeDivisorClass η = (mk hI.toInvertibleSheaf)⁻¹ := primeDivisorClass_def η
    have hξ : (vanishingIdeal (X:=X') ⟨closure {(ξ : X')},isClosed_closure⟩).IsEffectiveCartier :=
      isEffectiveCartier_vanishingIdeal_closure_singleton ξ.property
    calc
      _ = LineBundleClass.pullback g (mk hI.toInvertibleSheaf)⁻¹ :=
        congrArg (LineBundleClass.pullback g) hC
      _ = (LineBundleClass.pullback g (mk hI.toInvertibleSheaf))⁻¹ :=
        pullback_inv g _
      _ = (mk hJ.toInvertibleSheaf)⁻¹ :=
        congrArg Inv.inv (hI.pullback_mk_toInvertibleSheaf hJ)
      _ = (mk hξ.toInvertibleSheaf)⁻¹ :=
        congrArg Inv.inv (mk_toInvertibleSheaf_congr hJ hξ hEq)
      _ = _ := (primeDivisorClass_def ξ).symm
  have hηMem : (η : X) ∈ (I.support : Set X) := by
    change (η : X) ∈ ((vanishingIdeal (X:=X)
      ⟨closure {(η : X)},isClosed_closure⟩).support : Set X)
    rw [coe_support_vanishingIdeal]
    exact subset_closure rfl
  have hUnique (z : CodimensionOnePoint X') : g (z : X') = (η : X) ↔ z = ξ := by
    constructor
    · intro hz
      have hs : (z : X') ∈ (J.support : Set X') := by
        change (z : X') ∈ ((I.comap g).support : Set X')
        rw [support_comap,Closeds.coe_preimage]
        change g (z : X') ∈ (I.support : Set X)
        rw [hz]
        exact hηMem
      exact Subtype.ext ((hJ.mem_support_iff_eq_subschemeι_genericPoint z.property).mp
        (show (z : X') ∈ J.support from hs))
    · rintro rfl
      exact hπ
  exact ⟨hInt,ξ,rfl,hπ,hEq,hJ,hMax,hClass,hUnique⟩

end
end EPI.NativeScalarPrimePullback
