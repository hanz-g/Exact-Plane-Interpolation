import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Tensor
import TauCeti.AlgebraicGeometry.Cohomology.Affine

/-! On the same actual proper integral scheme of dimension at most one,
every nonzero morphism between invertible sheaves is surjective on
H¹. Its actual image after twisting by the dual target is an effective
Cartier ideal; the finite subscheme quotient has vanishing H¹. No
smoothness or Serre duality hypothesis. -/
namespace EPI.NativeIntegralCurveHOne
open AlgebraicGeometry CategoryTheory TopologicalSpace MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
  [RelativeDimensionLE 1 (X ↘ Spec (.of k))]

theorem actual_native_nonzero_line_HOne_surjective
    (A B : InvertibleSheaf X) (f : A.obj ⟶ B.obj) (hf : f ≠ 0) :
    Function.Surjective (cohomologyMapBaseLinear k X f 1) := by
  let T := B.tensorRightDualEquivalence
  let φ := InvertibleSheaf.twistedToUnit A B f
  have hφ : φ ≠ 0 := fun h =>
    hf ((InvertibleSheaf.twistedToUnit_eq_zero_iff A B f).mp h)
  let : Mono φ := (InvertibleSheaf.tensorProduct A B.dual).mono_of_ne_zero_to_unit φ hφ
  let J := φ.imageIdealSheaf
  have hJ : J.IsEffectiveCartier :=
    (InvertibleSheaf.tensorProduct A B.dual).isEffectiveCartier_imageIdealSheaf φ
  let j := J.subschemeι
  let : IsFinite (j ≫ X ↘ Spec (.of k)) :=
    hJ.isFinite_subschemeι_comp (f := X ↘ Spec (.of k))
  let C₁ : T.functor.obj A.obj ≅ J.sheaf :=
    (InvertibleSheaf.tensorProductObjIso A B.dual).symm ≪≫ φ.imageIdealSheafIso
  let C₂ : T.functor.obj B.obj ≅ 𝟙_ X.Modules := B.evaluationDualIso
  have hφeq : φ.imageIdealSheafIso.hom ≫ J.sheafιUnit = φ :=
    φ.imageIdealSheafIso_hom_ι
  have hc : C₁.hom ≫ J.sheafιUnit = T.functor.map f ≫ C₂.hom := by
    change ((InvertibleSheaf.tensorProductObjIso A B.dual).inv ≫
      φ.imageIdealSheafIso.hom) ≫ J.sheafιUnit = (f ▷ B.dual.obj) ≫ B.evaluationDualIso.hom
    rw [Category.assoc, hφeq]
    change (InvertibleSheaf.tensorProductObjIso A B.dual).inv ≫
      InvertibleSheaf.twistedToUnit A B f = _
    rw [InvertibleSheaf.twistedToUnit_def,Iso.inv_hom_id_assoc]
  let e₁ : A.obj ≅ T.inverse.obj J.sheaf :=
    T.unitIso.app A.obj ≪≫ T.inverse.mapIso C₁
  let e₂ : B.obj ≅ T.inverse.obj (𝟙_ X.Modules) :=
    T.unitIso.app B.obj ≪≫ T.inverse.mapIso C₂
  have hNat : f ≫ (T.unitIso.app B.obj).hom =
      (T.unitIso.app A.obj).hom ≫ T.inverse.map (T.functor.map f) :=
    T.unitIso.hom.naturality f
  have hSq : f ≫ e₂.hom = e₁.hom ≫ T.inverse.map J.sheafιUnit := by
    calc
      f ≫ e₂.hom = (f ≫ (T.unitIso.app B.obj).hom) ≫ T.inverse.map C₂.hom :=
        (Category.assoc _ _ _).symm
      _ = ((T.unitIso.app A.obj).hom ≫ T.inverse.map (T.functor.map f)) ≫
          T.inverse.map C₂.hom := congrArg (· ≫ T.inverse.map C₂.hom) hNat
      _ = (T.unitIso.app A.obj).hom ≫
          T.inverse.map (T.functor.map f ≫ C₂.hom) := by
        rw [Functor.map_comp,Category.assoc]
      _ = (T.unitIso.app A.obj).hom ≫ T.inverse.map (C₁.hom ≫ J.sheafιUnit) :=
        congrArg (fun z : T.functor.obj A.obj ⟶ 𝟙_ X.Modules =>
          (T.unitIso.app A.obj).hom ≫ T.inverse.map z) hc.symm
      _ = e₁.hom ≫ T.inverse.map J.sheafιUnit := by
        change (T.unitIso.app A.obj).hom ≫ T.inverse.map (C₁.hom ≫ J.sheafιUnit) =
          ((T.unitIso.app A.obj).hom ≫ T.inverse.map C₁.hom) ≫ T.inverse.map J.sheafιUnit
        rw [Functor.map_comp, Category.assoc]
  let S : ShortComplex X.Modules :=
    ShortComplex.mk J.sheafι J.toPushforwardSubscheme J.sheafι_toPushforwardSubscheme
  let S' := S.map (tensorRight B.obj)
  have : (tensorRight B.obj).IsEquivalence := by
    rw [← B.tensorRightDualEquivalence_inverse]
    infer_instance
  have hS : S'.ShortExact := J.shortExact_toPushforwardSubscheme.map_of_exact (tensorRight B.obj)
  let U : J.subscheme.Modules := 𝟙_ J.subscheme.Modules
  let N := (Scheme.Modules.pullback j).obj B.obj
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X B.obj := B.property
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible J.subscheme N :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback j B.obj
  have hVanZ : Subsingleton (Cohomology (U ⊗ N) 1) :=
    subsingleton_cohomology_succ_of_isAffineHom (j ≫ X ↘ Spec (.of k)) (U ⊗ N) 0
  have hVan : Subsingleton (Cohomology S'.X₃ 1) := by
    change Subsingleton (Cohomology ((pushforward j).obj U ⊗ B.obj) 1)
    exact (j.subsingleton_cohomology_tensor_pullback_iff_pushforward_tensor
      U B.obj (Iso.refl N) 1).mp hVanZ
  have hSurj : Function.Surjective (cohomologyMapBaseLinear k X (T.inverse.map J.sheafιUnit) 1) := by
    change Function.Surjective (cohomologyMapBaseLinear k X S'.f 1)
    intro y
    have h0 : cohomologyMap S'.g 1 y = 0 := hVan.elim _ _
    obtain ⟨x,hx⟩ := (exact_cohomologyMap_cohomologyMap hS 1 y).mp h0
    exact ⟨x,hx⟩
  have hSurj' : Function.Surjective
      (cohomologyMapBaseLinear k X (e₁.hom ≫ T.inverse.map J.sheafιUnit) 1) := by
    rw [cohomologyMapBaseLinear_comp]
    exact hSurj.comp (cohomologyBaseLinearEquivOfIso k e₁ 1).surjective
  rw [← hSq,cohomologyMapBaseLinear_comp] at hSurj'
  intro y
  let e := cohomologyBaseLinearEquivOfIso k e₂ 1
  obtain ⟨x,hx⟩ := hSurj' (e y)
  exact ⟨x,e.injective hx⟩

/-- In particular, the literal morphism corresponding to any nonzero
global section is surjective on H¹. -/
theorem actual_native_nonzero_section_HOne_surjective
    (L : InvertibleSheaf X) (s : Γ(L.obj,⊤)) (hs : s ≠ 0) :
    Function.Surjective (cohomologyMapBaseLinear k X (L.obj.unitHomEquivTop.symm s) 1) := by
  let U : X.Modules := 𝟙_ X.Modules
  let u : U ⟶ L.obj := L.obj.unitHomEquivTop.symm s
  have hu : u ≠ 0 := by
    intro hz
    apply hs
    calc
      s = L.obj.unitHomEquivTop u := (Equiv.apply_symm_apply _ _).symm
      _ = L.obj.unitHomEquivTop (0 : U ⟶ L.obj) := congrArg L.obj.unitHomEquivTop hz
      _ = 0 := unitHomEquivTop_zero _
  let A := InvertibleSheaf.trivial X
  let e := InvertibleSheaf.trivialObjIsoUnit X
  let f : A.obj ⟶ L.obj := e.hom ≫ u
  have hf : f ≠ 0 := fun h => hu ((Limits.comp_eq_zero_iff_of_epi e.hom).mp h)
  have hSurj := actual_native_nonzero_line_HOne_surjective k A L f hf
  change Function.Surjective (cohomologyMapBaseLinear k X (e.hom ≫ u) 1) at hSurj
  rw [cohomologyMapBaseLinear_comp] at hSurj
  intro y
  obtain ⟨x,hx⟩ := hSurj y
  exact ⟨cohomologyMapBaseLinear k X e.hom 1 x,hx⟩

end
end EPI.NativeIntegralCurveHOne
