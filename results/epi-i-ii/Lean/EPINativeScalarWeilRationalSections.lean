import EPINativeScalarWeilDivisor
import EPINativeScalarPrimeOrder
import EPINativeCartierRationalSectionBasis
import EPINativeCartierWeilNormalComparison
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange

/-! On the actual reduced scalar prime roster, the signed Weil
divisor's native Cartier global sections lift with their exact
rational readback. The class comparison gives actual scalar
cohomology equality. Points over the original generic point have
zero coefficient and every pulled nonzero rational function is a
unit there. This permits unrescaled polynomial coefficient descent
without choosing an arbitrary rational trivialization of a line
bundle isomorphism. -/
namespace EPI.NativeScalarWeilRationalSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open SchemeWeilDivisor Scheme.CartierDivisor
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.NativeCartierRationalSectionBasis
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

attribute [local instance] IsNormalScheme.of_uniqueFactorizationMonoid_stalk
local instance {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (y : CodimensionOnePoint X) : IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
  IsNormalScheme.isDiscreteValuationRing_stalk _ y.property

private theorem order_zero_above_generic
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (g : Y ⟶ X) [IsDominant g] (z : Y) (hz : g z = genericPoint X)
    (f : X.functionField) (hf : f ≠ 0) :
    Y.ord (g.functionFieldMap f) z = 0 := by
  obtain ⟨U,_,a,hU,hRead,hUnit⟩ := exists_isUnit_germ_eq X f hf
  let _ : Nonempty U := hU
  have hgU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hU)
  have hzU : z ∈ g ⁻¹ᵁ U := by
    change g z ∈ U
    rw [hz]
    exact hgU
  let _ : Nonempty (g ⁻¹ᵁ U) := ⟨⟨z,hzU⟩⟩
  have hF : g.functionFieldMap f =
      Y.germToFunctionField (g ⁻¹ᵁ U) ((g.app U) a) :=
    (congrArg g.functionFieldMap hRead.symm).trans
      (ConcreteCategory.congr_hom (g.germToFunctionField_functionFieldMap U) a)
  exact (congrArg (fun t : Y.functionField => Y.ord t z) hF).trans
    (Y.ord_of_isUnit (hUnit.map (g.app U).hom) hzU)

private theorem actual_native_weil_cartier_line_class
    {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (D : SchemeWeilDivisor X) :
    let C := equivCartierDivisorOfUniqueFactorizationMonoid D
    (weilToLineBundleClassHom X D).toMul = LineBundleClass.mk C.toInvertibleSheaf := by
  intro C
  have hC : C.toWeilDivisor = D := toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid D
  calc
    _ = (weilToLineBundleClassHom X C.toWeilDivisor).toMul :=
      congrArg (fun W : SchemeWeilDivisor X => (weilToLineBundleClassHom X W).toMul) hC.symm
    _ = C.toLineBundleClass :=
      congrArg Additive.toMul (weilToLineBundleClassHom_toWeilDivisor C)
    _ = _ := rfl

/-- Same actual scalar divisor roster, finite class and actual global
sections with unchanged rational-function readback. All native
cohomology ranks of this signed divisor remain the same. -/
theorem actual_native_scalar_weil_rational_sections
    {k L : Type u} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    {X Y : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsIntegral Y] [IsNoetherian Y]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
    [X.Over (Spec (CommRingCat.of k))] [IsProper (X ↘ Spec (CommRingCat.of k))]
    [Y.Over (Spec (CommRingCat.of L))]
    [Nonempty (⊤ : X.Opens)] [Nonempty (⊤ : Y.Opens)]
    (g : Y ⟶ X)
    (H : IsPullback g (Y ↘ Spec (CommRingCat.of L)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (D : SchemeWeilDivisor X) :
    let _ : Flat g := MorphismProperty.of_isPullback H.flip inferInstance
    let _ : IsDominant g := isDominant_iff_genericPoint_eq.mpr g.genericPoint_eq_of_flat
    ∃ p : CodimensionOnePoint X → CodimensionOnePoint Y,
      (∀ η : CodimensionOnePoint X, g (p η : Y) = (η : X)) ∧ Function.Injective p ∧
      (∀ η : CodimensionOnePoint X,
        (Scheme.IdealSheafData.vanishingIdeal (X:=X) ⟨closure {(η : X)},isClosed_closure⟩).comap g =
          Scheme.IdealSheafData.vanishingIdeal (X:=Y) ⟨closure {(p η : Y)},isClosed_closure⟩) ∧
      (∀ z : CodimensionOnePoint Y, g (z : Y) ≠ genericPoint X ↔ z ∈ Set.range p) ∧
      let W := WeilDivisor.pushforward p D
      (∀ η : CodimensionOnePoint X, WeilDivisor.coeff W (p η) = WeilDivisor.coeff D η) ∧
      (∀ z : CodimensionOnePoint Y, z ∉ Set.range p → WeilDivisor.coeff W z = 0) ∧
      LineBundleClass.pullback g (weilToLineBundleClassHom X D).toMul =
        (weilToLineBundleClassHom Y W).toMul ∧
      let C := equivCartierDivisorOfUniqueFactorizationMonoid D
      let C' := equivCartierDivisorOfUniqueFactorizationMonoid W
      (∀ n : ℕ, Module.finrank L (Cohomology C'.sheaf n) = Module.finrank k (Cohomology C.sheaf n)) ∧
      Module.finrank L Γ(C'.sheaf,⊤) = Module.finrank k Γ(C.sheaf,⊤) ∧
      ∀ s : Γ(C.sheaf,⊤), ∃ t : Γ(C'.sheaf,⊤),
        nativeCartierRationalRead L C' t = g.functionFieldMap (nativeCartierRationalRead k C s) := by
  classical
  intro hFlat hDom
  let _ : Flat g := hFlat
  let _ : IsDominant g := hDom
  obtain ⟨p,hP,hInj,hIdeal,hRange,hCoeff,hOutside,hClass⟩ :=
    NativeScalarWeilDivisor.actual_native_scalar_weil_divisor
      (X ↘ Spec (CommRingCat.of k)) (Y ↘ Spec (CommRingCat.of L)) g H
  let W := WeilDivisor.pushforward p D
  let C := equivCartierDivisorOfUniqueFactorizationMonoid D
  let C' := equivCartierDivisorOfUniqueFactorizationMonoid W
  have hC : C.toWeilDivisor = D := toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid D
  have hC' : C'.toWeilDivisor = W := toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid W
  have hMk : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj C.toInvertibleSheaf) =
      LineBundleClass.mk C'.toInvertibleSheaf := by
    calc
      _ = LineBundleClass.pullback g (LineBundleClass.mk C.toInvertibleSheaf) :=
        (LineBundleClass.pullback_mk g C.toInvertibleSheaf).symm
      _ = LineBundleClass.pullback g (weilToLineBundleClassHom X D).toMul :=
        congrArg (LineBundleClass.pullback g) (actual_native_weil_cartier_line_class D).symm
      _ = (weilToLineBundleClassHom Y W).toMul := hClass D
      _ = _ := actual_native_weil_cartier_line_class W
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hMk
  let e' : (Scheme.Modules.pullback g).obj C.sheaf ≅ C'.sheaf :=
    eqToIso (InvertibleSheaf.pullback_obj_obj g C.toInvertibleSheaf).symm ≪≫ e
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (CommRingCat.of k))
  let _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (CommRingCat.of k))
  have hRank (n : ℕ) : Module.finrank L (Cohomology C'.sheaf n) =
      Module.finrank k (Cohomology C.sheaf n) :=
    ((cohomologyBaseLinearEquivOfIso L e' n).symm.finrank_eq).trans
      (finrank_cohomology_pullback_eq_of_isPullback H C.sheaf n)
  have hGamma : Module.finrank L Γ(C'.sheaf,⊤) = Module.finrank k Γ(C.sheaf,⊤) :=
    ((cohomologyZeroBaseLinearEquiv L Y C'.sheaf).symm.finrank_eq).trans
      ((hRank 0).trans (cohomologyZeroBaseLinearEquiv k X C.sheaf).finrank_eq)
  refine ⟨p,hP,hInj,hIdeal,hRange,hCoeff D,hOutside D,hClass D,hRank,hGamma,?_⟩
  intro s
  let f := nativeCartierRationalRead k C s
  let a : Γ(Scheme.rationalFunctions X,⊤) := Scheme.Modules.Hom.app C.sheafι ⊤ s
  have ha : a ∈ SchemeWeilDivisor.sections D ⊤ := by
    have he := C.sheafι_app_mem ⊤ s
    rw [C.actual_sections_eq_toWeilDivisor_normal ⊤,hC] at he
    exact he
  have hf : f = Scheme.rationalFunctionsEquiv (⊤ : X.Opens) a :=
    actual_native_cartier_rational_read_apply k C s
  let r : Γ(Scheme.rationalFunctions Y,⊤) :=
    (Scheme.rationalFunctionsEquiv (⊤ : Y.Opens)).symm (g.functionFieldMap f)
  have hr : Scheme.rationalFunctionsEquiv (⊤ : Y.Opens) r = g.functionFieldMap f :=
    (Scheme.rationalFunctionsEquiv (⊤ : Y.Opens)).apply_symm_apply _
  have hMem : r ∈ C'.sections ⊤ := by
    rw [C'.actual_sections_eq_toWeilDivisor_normal ⊤,hC']
    apply SchemeWeilDivisor.mem_sections_iff.mpr
    by_cases h0 : f = 0
    · left
      rw [hr,h0,map_zero]
    right
    have hLow (η : CodimensionOnePoint X) : -WeilDivisor.coeff D η ≤ X.ord f η := by
      have hh := (SchemeWeilDivisor.mem_sections_iff.mp ha).resolve_left
        (fun he => h0 (hf.trans he)) η trivial
      rw [← hf] at hh
      exact hh
    intro z _
    by_cases hz : g (z : Y) = genericPoint X
    · have hzOut : z ∉ Set.range p := fun h => (hRange z).mpr h hz
      have hz0 : WeilDivisor.coeff W z = 0 := hOutside D z hzOut
      have hzOrd : Y.ord (g.functionFieldMap f) z = 0 := order_zero_above_generic g z hz f h0
      rw [hr,hz0,neg_zero,hzOrd]
    · obtain ⟨η,rfl⟩ := (hRange z).mp hz
      have hWη : WeilDivisor.coeff W (p η) = WeilDivisor.coeff D η := hCoeff D η
      have hOrd : Y.ord (g.functionFieldMap f) (p η : Y) = X.ord f (η : X) :=
        NativeScalarPrimeOrder.actual_native_scalar_prime_order
          (X ↘ Spec (CommRingCat.of k)) (Y ↘ Spec (CommRingCat.of L)) g H η (p η) (hP η) f
      rw [hr,hWη,hOrd]
      exact hLow η
  refine ⟨Scheme.CartierDivisor.sectionMk r hMem,?_⟩
  rw [actual_native_cartier_rational_read_apply,Scheme.CartierDivisor.sheafι_app_sectionMk,hr]

end
end EPI.NativeScalarWeilRationalSections
