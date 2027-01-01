import EPIPaperICommonTraceAdjoint094
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.IdealSheaf

/-! II 10.2 and 10.4. A component of the actual zero scheme. -/

namespace EPI.Incidence.Adjoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open MonoidalCategory CategoryTheory.Limits
open EPI.Incidence.SurfaceTrace
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open Scheme.IdealSheafData TopologicalSpace
open EPI.ExtRow

section
/-! Paper II, Lemmas 10.2 and 10.4. A component of the given Cartier divisor. -/
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)

include d in
/-- The component is taken in the zero scheme of the given map of
lines. Merely replacing that divisor by a linearly equivalent one
would lose the annihilator of the extension. -/
theorem actual_component (I : X.IdealSheafData) (c : I.IsEffectiveCartier)
    (b : LineBundleClass X)
    (neg : classIntersectionNumber K X b (mk c.toInvertibleSheaf)⁻¹ < 0) :
    ∃ (J : X.IdealSheafData) (_ : IsIntegral J.subscheme) (h : J.IsEffectiveCartier),
      I ≤ J ∧ classIntersectionNumber K X b (mk h.toInvertibleSheaf)⁻¹ < 0 := by
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have : IsNormalScheme X := IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  let D := c.toCartierDivisor.toWeilDivisor
  have hd : 0 ≤ D :=
    (isEffective_iff_toWeilDivisor_nonneg _).mp c.isEffective_toCartierDivisor
  have e : classIntersectionNumber K X b (weilToLineBundleClassHom X D).toMul < 0 := by
    rw [show D = c.toCartierDivisor.toWeilDivisor from rfl,weilToLineBundleClassHom_toWeilDivisor,
      c.toLineBundleClass_toCartierDivisor]
    exact neg
  obtain ⟨η,hη,hlt⟩ : ∃ η ∈ D.support,
      classIntersectionNumber K X b (LineBundleClass.primeDivisorClass η) < 0 := by
    by_contra! h
    rw [classIntersectionNumber_weilToLineBundleClassHom_right K d.le,Finsupp.sum] at e
    exact e.not_ge (Finset.sum_nonneg fun η hη => mul_nonneg (hd η) (h η hη))
  refine ⟨_,inferInstance,isEffectiveCartier_vanishingIdeal_closure_singleton η.property,
    le_support_iff_le_vanishingIdeal.mp ?_,hlt⟩
  have r : (η : X) ∈ I.support := by
    by_contra t
    exact (WeilDivisor.coeff_pos_of_mem_support hd hη).ne'
      ((c.coeff_toWeilDivisor_eq_zero_iff η).mpr t)
  exact closure_minimal (Set.singleton_subset_iff.mpr r) I.support.isClosed
end

section
/-! Paper II, Lemmas 10.2 and 10.4. A negative restriction prevents all maps to a curve. -/
variable [X.IsProjectiveOver K] (d : topologicalKrullDim X ≤ 2)
  {I : X.IdealSheafData} [IsIntegral I.subscheme] (c : I.IsEffectiveCartier)
  (L : InvertibleSheaf X)

include d in
theorem no_map_to_curve
    (neg : classIntersectionNumber K X (mk c.toInvertibleSheaf)⁻¹ (mk L)⁻¹ < 0) :
    Subsingleton (L.obj ⟶ I.pushforwardSubscheme) := by
  rw [LineBundleClass.inv_mk L] at neg
  have h := restriction_zero K d c L.dual neg
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L.dual
  let U := (β_ I.pushforwardSubscheme L.dual.obj) ≪≫ I.tensorPushforwardSubschemeIso E
  let e := ((cohomologyFunctor X 0).mapIso U).addCommGroupIsoToAddEquiv
  refine ⟨fun a b => (L.cohomologyZeroTensorDualEquivHom I.pushforwardSubscheme).symm.injective
    (e.injective ?_)⟩
  exact h.elim _ _

omit [IsIntegral I.subscheme] [X.IsProjectiveOver K] in
theorem lift_ideal {M : X.Modules} (f : M ⟶ 𝟙_ X.Modules)
    (h : f ≫ I.toPushforwardSubscheme = 0) :
    ∃ g : M ⟶ I.sheaf, g ≫ I.sheafι = f := by
  have e := I.shortExact_toPushforwardSubscheme
  exact ⟨e.exact.lift f h,e.exact.lift_f f h⟩
end

section
/-! Paper II, Lemmas 10.2 and 10.4. Descent to the ideal of the chosen component. -/
variable {A B : X.Modules} (P : ExtRow A B) (U : X.Modules ≌ X.Modules)
  [U.functor.PreservesZeroMorphisms] [U.inverse.PreservesZeroMorphisms]

theorem reduce_to_ideal (I : X.IdealSheafData)
    (none : Subsingleton (U.functor.obj B ⟶ I.pushforwardSubscheme))
    (f : U.functor.obj P.E ⟶ 𝟙_ X.Modules)
    (nz : U.functor.map P.i ≫ f ≠ 0)
    (h : U.functor.map P.i ≫ f ≫ I.toPushforwardSubscheme = 0) :
    ∃ g : P.E ⟶ U.inverse.obj I.sheaf, P.i ≫ g ≠ 0 := by
  have : Epi P.p := P.short.epi_g
  have : Mono P.i := P.short.mono_f
  have S := P.short.map U.functor
  have q : f ≫ I.toPushforwardSubscheme = 0 := by
    have := S.epi_g
    let e := S.exact.desc (f ≫ I.toPushforwardSubscheme) h
    have z : U.functor.map P.p ≫ e = f ≫ I.toPushforwardSubscheme :=
      S.exact.g_desc _ _
    rw [none.elim e 0,comp_zero] at z
    exact z.symm
  obtain ⟨w,hw⟩ := lift_ideal f q
  refine ⟨U.unit.app P.E ≫ U.inverse.map w,fun e => nz ?_⟩
  have k : U.functor.map P.i ≫ w = 0 := by
    apply U.inverse.map_injective
    rw [Functor.map_comp,Functor.map_zero]
    apply (cancel_epi (U.unit.app A)).mp
    have m : P.i ≫ U.unit.app P.E = U.unit.app A ≫ U.inverse.map (U.functor.map P.i) :=
      U.unit.naturality P.i
    rw [← Category.assoc,← m,Category.assoc,comp_zero]
    exact e
  rw [← hw,← Category.assoc,k,zero_comp]
end

section
/-! Paper II, Lemmas 10.2 and 10.4. Divide the target of an extension morphism by a prime component. -/
variable [X.IsProjectiveOver K] (d : topologicalKrullDim X ≤ 2)
  {I : X.IdealSheafData} [IsIntegral I.subscheme] (c : I.IsEffectiveCartier)
  (A B L : InvertibleSheaf X) (P : ExtRow A.obj B.obj) (f : P.E ⟶ L.obj)

include d in
theorem divide_map
    (neg : classIntersectionNumber K X (mk c.toInvertibleSheaf)⁻¹ (mk L * (mk B)⁻¹) < 0)
    (n : P.i ≫ f ≠ 0) (e : (A.twistedToUnit L (P.i ≫ f)).imageIdealSheaf ≤ I) :
    ∃ g : P.E ⟶ (c.toInvertibleSheaf.tensorProduct L).obj, P.i ≫ g ≠ 0 := by
  let U := InvertibleSheaf.tensorRightDualEquivalence L
  have : U.functor.PreservesZeroMorphisms := ⟨fun _ _ => by simp [U]⟩
  have : U.inverse.PreservesZeroMorphisms := ⟨fun _ _ => by simp [U]⟩
  let v : U.functor.obj P.E ⟶ 𝟙_ X.Modules := (f ▷ L.dual.obj) ≫ L.evaluationDualIso.hom
  let m : (A.tensorProduct L.dual).obj ≅ U.functor.obj A.obj := A.tensorProductObjIso L.dual
  let t := A.twistedToUnit L (P.i ≫ f)
  have eq : t = m.hom ≫ U.functor.map P.i ≫ v := by
    unfold t
    rw [InvertibleSheaf.twistedToUnit_def,comp_whiskerRight,Category.assoc]
    rfl
  have z : U.functor.map P.i ≫ v ≠ 0 := by
    intro h
    apply n
    apply (InvertibleSheaf.twistedToUnit_eq_zero_iff A L _).mp
    exact eq.trans (by rw [h,comp_zero])
  have h : U.functor.map P.i ≫ v ≫ I.toPushforwardSubscheme = 0 := by
    obtain ⟨g,hg⟩ := (t.imageIdealSheaf_le_iff I).mp e
    apply (cancel_epi m.hom).mp
    rw [comp_zero,← Category.assoc (U.functor.map P.i),← Category.assoc,← eq,← hg,
      Category.assoc]
    have r : I.sheafι ≫ I.toPushforwardSubscheme = 0 :=
      I.sheafι_toPushforwardSubscheme
    rw [r,comp_zero]
  have q : Subsingleton (U.functor.obj B.obj ⟶ I.pushforwardSubscheme) := by
    have r : classIntersectionNumber K X (mk c.toInvertibleSheaf)⁻¹
        (mk (B.tensorProduct L.dual))⁻¹ < 0 := by
      rw [LineBundleClass.mk_tensorProduct,← LineBundleClass.inv_mk,mul_inv,inv_inv,mul_comm]
      exact neg
    have g := no_map_to_curve d c _ r
    exact ⟨fun a b => (cancel_epi (B.tensorProductObjIso L.dual).hom).mp (g.elim _ _)⟩
  obtain ⟨g,hg⟩ := reduce_to_ideal P U I q v z h
  let w : (c.toInvertibleSheaf.tensorProduct L).obj ≅ U.inverse.obj I.sheaf := c.toInvertibleSheaf.tensorProductObjIso L
  refine ⟨g ≫ w.inv,fun k => hg ?_⟩
  apply (cancel_mono w.inv).mp
  rw [Category.assoc,zero_comp]
  exact k
end

end
end EPI.Incidence.Adjoint
