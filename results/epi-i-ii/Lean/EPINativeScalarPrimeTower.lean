import EPINativeScalarPrimePullback
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.Topology.KrullDimension.Basic

/-! The unique reduced scalar prime is compatible with a tower of
actual Cartesian field extensions. The intermediate field need not
be algebraically closed: both primes descend from the same prime
over the original algebraically closed ground. The literal closure
ideals, their actual codimension-one points, their maximal ideals
and their native Cartier line classes are compatible. -/
namespace EPI.NativeScalarPrimeTower
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_scalar_prime_tower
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
    h (ξM : XM) = (ξL : XL) ∧
    (vanishingIdeal (X:=XL) ⟨closure {(ξL : XL)},isClosed_closure⟩).comap h =
      vanishingIdeal (X:=XM) ⟨closure {(ξM : XM)},isClosed_closure⟩ ∧
    (IsLocalRing.maximalIdeal (XL.presheaf.stalk (h (ξM : XM)))).map
      (h.stalkMap (ξM : XM)).hom = IsLocalRing.maximalIdeal (XM.presheaf.stalk (ξM : XM)) ∧
    LineBundleClass.pullback h (primeDivisorClass ξL) = primeDivisorClass ξM := by
  let _ : Flat h := MorphismProperty.of_isPullback Hh.flip inferInstance
  let _ : Flat gL := MorphismProperty.of_isPullback HL.flip inferInstance
  obtain ⟨_,zL,_,hπL,hEqL,_,_,hClassL,hUniL⟩ :=
    NativeScalarPrimePullback.actual_native_scalar_prime_pullback π πL gL HL η
  obtain ⟨_,zM,_,hπM,hEqM,_,_,hClassM,hUniM⟩ :=
    NativeScalarPrimePullback.actual_native_scalar_prime_pullback π πM gM HM η
  have heL : ξL = zL := (hUniL ξL).mp hL
  have heM : ξM = zM := (hUniM ξM).mp hM
  subst ξL
  subst ξM
  have hCompPt : gL (h (zM : XM)) = (η : X) :=
    (congrArg (fun f : XM ⟶ X => f (zM : XM)) hComp).trans hπM
  have hle : Order.coheight (h (zM : XM)) ≤ 1 :=
    ((Flat.generalizingMap h).coheight_apply_le_coheight h.continuous (zM : XM)).trans
      zM.property.le
  have hne : Order.coheight (h (zM : XM)) ≠ 0 := by
    intro h0
    have hgen : h (zM : XM) = genericPoint XL :=
      TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp h0)
    have hη : (η : X) = genericPoint X :=
      hCompPt.symm.trans ((congrArg gL hgen).trans gL.genericPoint_eq_of_flat)
    have hz : Order.coheight (η : X) = 0 := by
      rw [hη,Order.coheight_eq_zero]
      exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
    exact zero_ne_one (hz.symm.trans η.property)
  let w : CodimensionOnePoint XL :=
    ⟨h (zM : XM),le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne)⟩
  have hw : w = zL := (hUniL w).mp hCompPt
  have hProj : h (zM : XM) = (zL : XL) := congrArg Subtype.val hw
  let I : X.IdealSheafData := vanishingIdeal ⟨closure {(η : X)},isClosed_closure⟩
  let J : XL.IdealSheafData := vanishingIdeal ⟨closure {(zL : XL)},isClosed_closure⟩
  let K : XM.IdealSheafData := vanishingIdeal ⟨closure {(zM : XM)},isClosed_closure⟩
  have hJK : J.comap h = K := calc
    _ = (I.comap gL).comap h := congrArg (fun A : XL.IdealSheafData => A.comap h) hEqL.symm
    _ = I.comap (h ≫ gL) := (I.comap_comp h gL).symm
    _ = I.comap gM := congrArg (fun f : XM ⟶ X => I.comap f) hComp
    _ = _ := hEqM
  have hJ : J.stalkIdeal (h (zM : XM)) =
      IsLocalRing.maximalIdeal (XL.presheaf.stalk (h (zM : XM))) :=
    hProj.symm ▸ (show J.stalkIdeal (zL : XL) =
      IsLocalRing.maximalIdeal (XL.presheaf.stalk (zL : XL)) from
        stalkIdeal_vanishingIdeal_closure_singleton_self (zL : XL))
  have hMax : (IsLocalRing.maximalIdeal (XL.presheaf.stalk (h (zM : XM)))).map
      (h.stalkMap (zM : XM)).hom = IsLocalRing.maximalIdeal (XM.presheaf.stalk (zM : XM)) := calc
    _ = (J.stalkIdeal (h (zM : XM))).map (h.stalkMap (zM : XM)).hom :=
      congrArg (Ideal.map (h.stalkMap (zM : XM)).hom) hJ.symm
    _ = (J.comap h).stalkIdeal (zM : XM) := (stalkIdeal_comap J h (zM : XM)).symm
    _ = K.stalkIdeal (zM : XM) := congrArg (fun A : XM.IdealSheafData => A.stalkIdeal (zM : XM)) hJK
    _ = _ := stalkIdeal_vanishingIdeal_closure_singleton_self (zM : XM)
  have hClass : LineBundleClass.pullback h (primeDivisorClass zL) =
      primeDivisorClass zM := calc
    _ = LineBundleClass.pullback h (LineBundleClass.pullback gL (primeDivisorClass η)) :=
      congrArg (LineBundleClass.pullback h) hClassL.symm
    _ = LineBundleClass.pullback (h ≫ gL) (primeDivisorClass η) :=
      LineBundleClass.pullback_comp h gL _
    _ = LineBundleClass.pullback gM (primeDivisorClass η) :=
      congrArg (fun f : XM ⟶ X => LineBundleClass.pullback f (primeDivisorClass η)) hComp
    _ = _ := hClassM
  exact ⟨hProj,hJK,hMax,hClass⟩

end
end EPI.NativeScalarPrimeTower
