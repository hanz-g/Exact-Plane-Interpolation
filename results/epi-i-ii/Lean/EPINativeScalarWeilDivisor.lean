import EPINativeScalarPrimePullback
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.Topology.KrullDimension.Basic

/-! Actual scalar extension of finite Weil divisors over the original
algebraically closed field. Reduced prime multiplicity one defines
an injective map on the original codimension-one points. Its image
exhausts all scalar codimension-one points not over the original
generic point, and finite divisor transport commutes with the actual
native line-bundle class map. -/
namespace EPI.NativeScalarWeilDivisor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
open Scheme.CartierDivisor (weilToLineBundleClassHom)

theorem actual_native_scalar_weil_divisor
    {k L : Type u} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    {X X' : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    [IsIntegral X'] [IsNoetherian X']
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ x : X', UniqueFactorizationMonoid (X'.presheaf.stalk x)]
    (π : X ⟶ Spec (CommRingCat.of k)) (π' : X' ⟶ Spec (CommRingCat.of L))
    (g : X' ⟶ X)
    (H : IsPullback g π' π (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :
    ∃ p : CodimensionOnePoint X → CodimensionOnePoint X',
      (∀ η : CodimensionOnePoint X, g (p η : X') = (η : X)) ∧ Function.Injective p ∧
      (∀ η : CodimensionOnePoint X, (vanishingIdeal (X:=X) ⟨closure {(η : X)},isClosed_closure⟩).comap g =
        vanishingIdeal (X:=X') ⟨closure {(p η : X')},isClosed_closure⟩) ∧
      (∀ z : CodimensionOnePoint X', g (z : X') ≠ genericPoint X ↔ z ∈ Set.range p) ∧
      (∀ D : SchemeWeilDivisor X, ∀ η : CodimensionOnePoint X,
        WeilDivisor.coeff (WeilDivisor.pushforward p D) (p η) = WeilDivisor.coeff D η) ∧
      (∀ D : SchemeWeilDivisor X, ∀ z : CodimensionOnePoint X', z ∉ Set.range p →
        WeilDivisor.coeff (WeilDivisor.pushforward p D) z = 0) ∧
      (∀ D : SchemeWeilDivisor X,
        LineBundleClass.pullback g (weilToLineBundleClassHom X D).toMul =
          (weilToLineBundleClassHom X' (WeilDivisor.pushforward p D)).toMul) := by
  classical
  let _ : Flat g := MorphismProperty.of_isPullback H.flip inferInstance
  have h (η : CodimensionOnePoint X) :
      ∃ ξ : CodimensionOnePoint X',
        g (ξ : X') = (η : X) ∧
        (vanishingIdeal (X:=X) ⟨closure {(η : X)},isClosed_closure⟩).comap g =
          vanishingIdeal (X:=X') ⟨closure {(ξ : X')},isClosed_closure⟩ ∧
        LineBundleClass.pullback g (primeDivisorClass η) = primeDivisorClass ξ ∧
        (∀ z : CodimensionOnePoint X', g (z : X') = (η : X) ↔ z = ξ) := by
    obtain ⟨_,ξ,_,hπ,hIdeal,_,_,hClass,hUnique⟩ :=
      NativeScalarPrimePullback.actual_native_scalar_prime_pullback π π' g H η
    exact ⟨ξ,hπ,hIdeal,hClass,hUnique⟩
  choose p hP hIdeal hClass hUnique using h
  have hInj : Function.Injective p := by
    intro a b hab
    apply Subtype.ext
    exact (hP a).symm.trans
      ((congrArg (fun z : CodimensionOnePoint X' => g (z : X')) hab).trans (hP b))
  have hRange (z : CodimensionOnePoint X') :
      g (z : X') ≠ genericPoint X ↔ z ∈ Set.range p := by
    constructor
    · intro hNot
      have hle : Order.coheight (g (z : X')) ≤ 1 :=
        ((Flat.generalizingMap g).coheight_apply_le_coheight g.continuous (z : X')).trans z.property.le
      have hne : Order.coheight (g (z : X')) ≠ 0 := fun h0 =>
        hNot (TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp h0))
      let η : CodimensionOnePoint X :=
        ⟨g (z : X'),le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne)⟩
      exact ⟨η,((hUnique η z).mp rfl).symm⟩
    · rintro ⟨η,rfl⟩ hGen
      have hη : (η : X) = genericPoint X := (hP η).symm.trans hGen
      have h0 : Order.coheight (η : X) = 0 := by
        rw [hη,Order.coheight_eq_zero]
        exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
      exact zero_ne_one (h0.symm.trans η.property)
  let A : SchemeWeilDivisor X →+ Additive (LineBundleClass X') :=
    (LineBundleClass.pullbackHom g).toAdditive.comp (weilToLineBundleClassHom X)
  let B : SchemeWeilDivisor X →+ Additive (LineBundleClass X') :=
    (weilToLineBundleClassHom X').comp (WeilDivisor.pushforward p)
  have hPoint (η : CodimensionOnePoint X) :
      A (WeilDivisor.ofPoint η) = B (WeilDivisor.ofPoint η) := by
    change (LineBundleClass.pullbackHom g).toAdditive
        (weilToLineBundleClassHom X (WeilDivisor.ofPoint η)) =
      weilToLineBundleClassHom X' (WeilDivisor.pushforward p (WeilDivisor.ofPoint η))
    rw [WeilDivisor.pushforward_ofPoint,weilToLineBundleClassHom_ofPoint,weilToLineBundleClassHom_ofPoint]
    exact congrArg Additive.ofMul (hClass η)
  have hEq (D : SchemeWeilDivisor X) : A D = B D := by
    induction D using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | single η n =>
      rw [WeilDivisor.single_eq_zsmul_ofPoint,map_zsmul,map_zsmul,hPoint]
  refine ⟨p,hP,hInj,hIdeal,hRange,?_,?_,?_⟩
  · intro D η
    exact WeilDivisor.coeff_pushforward_of_injective hInj D η
  · intro D z hz
    rw [WeilDivisor.coeff_eq_apply,WeilDivisor.pushforward_apply]
    exact Finsupp.mapDomain_of_notMem_range D z hz
  · intro D
    exact congrArg Additive.toMul (hEq D)

end
end EPI.NativeScalarWeilDivisor
