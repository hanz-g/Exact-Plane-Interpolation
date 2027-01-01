import EPINativeClosedBundleSectionKernel
import TauCeti.AlgebraicGeometry.Curves.Differentials
import TauCeti.AlgebraicGeometry.Curves.HighDegree
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-! An actual ordinary canonical double point on a smooth genus-two
curve gives h^0(O(2Q))=1 and a global section of O(3Q) nonzero at Q.
The canonical double-jet injectivity is the verified native geometric
input; both degree and kernel assertions are derived for the literal
powers of Q's ideal, with their actual sheaf inclusions. -/
namespace EPI.NativeOrdinaryPoleSection
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology sections_injective)
open scoped AlgebraicGeometry
universe u

theorem actual_native_genus_two_ordinary_pole_nonzero_section
    (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (q : Spec (.of k) ⟶ X)
    (hq : q ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hg : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2)
    (hCan : Function.Injective ((q.ker^2).subschemeι.pullbackSectionsLE
      (InvertibleSheaf.relativeDifferentials k X).obj ⊤ ⊤
      (q.ker^2).subschemeι.preimage_top.ge)) :
    ∃ (hJ : q.ker.IsEffectiveCartier) (hD : (q.ker^2).IsEffectiveCartier)
      (hE : (q.ker^3).IsEffectiveCartier),
      hJ.toInvertibleSheaf.eulerDegree k = -1 ∧
      hD.toInvertibleSheaf.eulerDegree k = -2 ∧
      hE.toInvertibleSheaf.eulerDegree k = -3 ∧
      Module.finrank k Γ(hD.toInvertibleSheaf.dual.obj,⊤) = 1 ∧
      Module.finrank k Γ(hE.toInvertibleSheaf.dual.obj,⊤) = 2 ∧
      ∃ s : Γ(hE.toInvertibleSheaf.dual.obj,⊤),
        q.ker.subschemeι.pullbackSectionsLE hE.toInvertibleSheaf.dual.obj ⊤ ⊤
          q.ker.subschemeι.preimage_top.ge s ≠ 0 := by
  let r := X ↘ Spec (.of k)
  let : Smooth r := SmoothOfRelativeDimension.smooth 1 r
  let : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 r :=
    TauCeti.AlgebraicGeometry.relativeDimensionLE_of_smoothOfRelativeDimension 1 r
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 0
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 1
  let J := q.ker
  let D := J^2
  let E := J^3
  let : IsClosedImmersion q := q.isClosedImmersion_of_comp_eq_id hq
  let : IsIso (J.subschemeι ≫ (X ↘ Spec (.of k))) := q.isIso_ker_subschemeι_comp hq
  have hJ : J.IsEffectiveCartier :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      (s := q) (f := r) (hs := hq)).isEffectiveCartier
  have hD : D.IsEffectiveCartier := TauCeti.isEffectiveCartier_pow hJ 2
  have hE : E.IsEffectiveCartier := TauCeti.isEffectiveCartier_pow hJ 3
  have hj : hJ.toInvertibleSheaf.eulerDegree k = -1 :=
    hJ.eulerDegree_toInvertibleSheaf_eq_neg_one_of_isIso k J
  have hd : hD.toInvertibleSheaf.eulerDegree k = -2 := by
    rw [← eulerDegree_mk, mk_toInvertibleSheaf_pow hJ 2,
      eulerDegree_pow_of_isIntegral,eulerDegree_mk,hj]
    norm_num
  have he : hE.toInvertibleSheaf.eulerDegree k = -3 := by
    rw [← eulerDegree_mk, mk_toInvertibleSheaf_pow hJ 3,
      eulerDegree_pow_of_isIntegral,eulerDegree_mk,hj]
    norm_num
  let Ω := InvertibleSheaf.relativeDifferentials k X
  let A : X.Modules := Ω.obj ⊗ D.sheaf
  let F := (InvertibleSheaf.toFiniteLocallyFree X).obj Ω
  let b : A ⟶ Ω.obj := Ω.obj ◁ D.sheafι ≫ (ρ_ Ω.obj).hom
  let B : A ⟶ Ω.obj ⊗ (𝟙_ X.Modules) := Ω.obj ◁ D.sheafι
  let : Mono B := (D.shortExact_tensor_toPushforwardSubscheme Ω.obj).mono_f
  have hB : Function.Injective (B.app ⊤) := sections_injective B
  have hb : Function.Injective (b.app ⊤) := by
    intro x y h
    apply hB
    apply (ConcreteCategory.bijective_of_isIso ((ρ_ Ω.obj).hom.app ⊤)).injective
    simpa only [b,B,Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] using h
  have hZero (y : Γ(A,⊤)) : y = 0 := by
    have hy : ∃! z : Γ(A,⊤), b.app ⊤ z = b.app ⊤ y :=
      ⟨y,rfl,fun z hz => hb hz⟩
    have hz := (EPI.NativeClosedBundleSectionKernel.actual_native_closed_bundle_section_kernel
      D F (b.app ⊤ y)).mpr hy
    let ev := D.subschemeι.pullbackSectionsLE Ω.obj ⊤ ⊤ D.subschemeι.preimage_top.ge
    have hEval : ev (b.app ⊤ y) = 0 := hz
    have hEval0 : ev (0 : Γ(Ω.obj,⊤)) = 0 := map_zero ev
    have hsy : b.app ⊤ y = 0 := hCan (hEval.trans hEval0.symm)
    have hb0 : b.app ⊤ (0 : Γ(A,⊤)) = 0 :=
      map_zero (ConcreteCategory.hom (b.app ⊤))
    exact hb (hsy.trans hb0.symm)
  let : Subsingleton Γ(A,⊤) := ⟨fun x y => (hZero x).trans (hZero y).symm⟩
  let L₂ := hD.toInvertibleSheaf.dual
  let L := hE.toInvertibleSheaf.dual
  have hc₂ : mk L₂.dual = mk hD.toInvertibleSheaf := by
    change mk hD.toInvertibleSheaf.dual.dual = mk hD.toInvertibleSheaf
    rw [← inv_mk hD.toInvertibleSheaf.dual,← inv_mk hD.toInvertibleSheaf,inv_inv]
  obtain ⟨e₂⟩ := mk_eq_mk_iff.mp hc₂
  let e : (Ω.tensorProduct L₂.dual).obj ≅ A :=
    InvertibleSheaf.tensorProductObjIso Ω L₂.dual ≪≫
      whiskerLeftIso Ω.obj (e₂ ≪≫ eqToIso hD.toInvertibleSheaf_obj)
  have hK : Module.finrank k (Cohomology (Ω.tensorProduct L₂.dual).obj 0) = 0 :=
    ((cohomologyBaseLinearEquivOfIso k e 0).trans
      (cohomologyZeroBaseLinearEquiv k X A)).finrank_eq.trans
        Module.finrank_zero_of_subsingleton
  have hL₂ : L₂.eulerDegree k = 2 := by
    change hD.toInvertibleSheaf.dual.eulerDegree k = 2
    rw [InvertibleSheaf.eulerDegree_dual,hd]
    norm_num
  have hRR :=
    finrank_cohomology_zero_sub_finrank_cohomology_zero_differentials_tensor_dual_of_smooth
      (k := k) L₂
  change (Module.finrank k (Cohomology L₂.obj 0) : ℤ) -
    Module.finrank k (Cohomology (Ω.tensorProduct L₂.dual).obj 0) =
      L₂.eulerDegree k + 1 - X.genus k at hRR
  rw [hK,hL₂,Scheme.genus_def,hg] at hRR
  have hC₂ : Module.finrank k (Cohomology L₂.obj 0) = 1 := by omega
  have hΓ₂ : Module.finrank k Γ(L₂.obj,⊤) = 1 :=
    (cohomologyZeroBaseLinearEquiv k X L₂.obj).finrank_eq.symm.trans hC₂
  have hL : L.eulerDegree k = 3 := by
    change hE.toInvertibleSheaf.dual.eulerDegree k = 3
    rw [InvertibleSheaf.eulerDegree_dual,he]
    norm_num
  have hgt : 2 * (Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) - 2 <
      L.eulerDegree k := by rw [hg,hL]; norm_num
  have h := InvertibleSheaf.finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth L hgt
  rw [hg,hL] at h
  have hC : Module.finrank k (Cohomology L.obj 0) = 2 := by omega
  have hΓ : Module.finrank k Γ(L.obj,⊤) = 2 :=
    (cohomologyZeroBaseLinearEquiv k X L.obj).finrank_eq.symm.trans hC
  have hClass : mk (L.tensorProduct hJ.toInvertibleSheaf) = mk L₂ := by
    change mk (hE.toInvertibleSheaf.dual.tensorProduct hJ.toInvertibleSheaf) =
      mk hD.toInvertibleSheaf.dual
    rw [mk_tensorProduct,← inv_mk hE.toInvertibleSheaf,← inv_mk hD.toInvertibleSheaf,
      mk_toInvertibleSheaf_pow hJ 3,mk_toInvertibleSheaf_pow hJ 2]
    group
  obtain ⟨eJ⟩ := mk_eq_mk_iff.mp hClass
  let K : X.Modules := L.obj ⊗ J.sheaf
  let eK : L₂.obj ≅ K := eJ.symm ≪≫
    InvertibleSheaf.tensorProductObjIso L hJ.toInvertibleSheaf ≪≫
    whiskerLeftIso L.obj (eqToIso hJ.toInvertibleSheaf_obj)
  let eΓ := (cohomologyZeroBaseLinearEquiv k X L₂.obj).symm.trans
    ((cohomologyBaseLinearEquivOfIso k eK 0).trans (cohomologyZeroBaseLinearEquiv k X K))
  have hΓK : Module.finrank k Γ(K,⊤) = 1 := eΓ.finrank_eq.symm.trans hΓ₂
  let : Module.Finite k Γ(K,⊤) := Module.finite_of_finrank_pos (by rw [hΓK]; decide)
  let a : K ⟶ L.obj := L.obj ◁ J.sheafι ≫ (ρ_ L.obj).hom
  let Amap : Γ(K,⊤) →ₗ[k] Γ(L.obj,⊤) :=
    (globalSectionsLinearEquivSectionsBaseTop k L.obj).symm.toLinearMap.comp
      ((((sectionsBasePresheafFunctor k).map a).app (op ⊤)).hom.comp
        (globalSectionsLinearEquivSectionsBaseTop k K).toLinearMap)
  have ha (y : Γ(K,⊤)) : Amap y = a.app ⊤ y := by
    change (((sectionsBasePresheafFunctor k).map a).app (op ⊤)).hom y = a.app ⊤ y
    exact sectionsBasePresheafFunctor_map_app_hom_apply k a (op ⊤) y
  refine ⟨hJ,hD,hE,hj,hd,he,hΓ₂,hΓ,?_⟩
  by_contra! hn
  have hs : Function.Surjective Amap := by
    intro s
    have h := (EPI.NativeClosedBundleSectionKernel.actual_native_closed_bundle_section_kernel
      J ((InvertibleSheaf.toFiniteLocallyFree X).obj L) s).mp (hn s)
    obtain ⟨y,hy,_⟩ := h
    exact ⟨y,(ha y).trans hy⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hs
  rw [hΓ,hΓK] at hle
  omega

end
end EPI.NativeOrdinaryPoleSection
