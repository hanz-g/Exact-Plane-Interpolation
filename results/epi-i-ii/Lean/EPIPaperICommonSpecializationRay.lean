import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import EPIPaperICommonApplicationPrimitiveOverTrait
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.BaseChange

/-! I, A. Primitive integral representatives on proper flat power-series families, without a lifting assumption on the central fibre. -/

namespace EPI.FastChain.Specialization
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct
universe u
variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
  [IsScalarTower R S N]


section
/-! Reduction of any module along a principal closed immersion. The kernel is exactly the parameter times the source, even without a choice of frame. -/
theorem principal {f : M →ₗ[R] N} (b : IsBaseChange S f)
    (q : Function.Surjective (algebraMap R S)) {π : R}
    (h : RingHom.ker (algebraMap R S) = Ideal.span {π}) :
    Function.Surjective f ∧ ∀ m, f m = 0 ↔ ∃ x, π • x = m := by
  let r := Algebra.linearMap R S
  let t : R →ₗ[R] R := LinearMap.mulLeft R π
  have e : Function.Exact t r := by
    intro y
    change y ∈ RingHom.ker (algebraMap R S) ↔ ∃ x, π*x = y
    rw [h,Ideal.mem_span_singleton]
    exact exists_congr fun x => eq_comm
  have k (x : M) : (r.rTensor M) ((TensorProduct.lid R M).symm x) =
      b.equiv.symm (f x) := by
    apply b.equiv.injective
    rw [TensorProduct.lid_symm_apply,LinearMap.rTensor_tmul,b.equiv_tmul,LinearEquiv.apply_symm_apply]
    change algebraMap R S 1 • f x = _
    rw [map_one,one_smul]
  constructor
  · intro y
    obtain ⟨x,hx⟩ := LinearMap.rTensor_surjective (g:=r) M q (b.equiv.symm y)
    refine ⟨TensorProduct.lid R M x,b.equiv.symm.injective ?_⟩
    rw [← k,LinearEquiv.symm_apply_apply,hx]
  intro m
  have he := rTensor_exact M e q ((TensorProduct.lid R M).symm m)
  rw [k,map_eq_zero_iff _ b.equiv.symm.injective] at he
  rw [he]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := (TensorProduct.lid R M).symm.surjective z
    refine ⟨x,?_⟩
    apply (TensorProduct.lid R M).symm.injective
    rw [← hz,TensorProduct.lid_symm_apply,TensorProduct.lid_symm_apply,
      LinearMap.rTensor_tmul,TensorProduct.tmul_smul]
    simp [t,TensorProduct.smul_tmul',smul_eq_mul]
  rintro ⟨x,rfl⟩
  refine ⟨(1:R) ⊗ₜ[R] x,?_⟩
  rw [LinearMap.rTensor_tmul,TensorProduct.lid_symm_apply,TensorProduct.tmul_smul]
  simp [t,TensorProduct.smul_tmul',smul_eq_mul]
end

section
/-! A frame-free principal restriction sequence on any affine open. -/
open BiranII.NativeClosedLineDiagram BiranII.NativeBasisShortExact
open EPI.ActualPrincipalSpecialization
variable {X : Scheme.{u}} (I : X.IdealSheafData) (V : X.Modules) [V.IsQuasicoherent] (τ : Γ(X,⊤))

set_option maxRecDepth 3000 in
theorem affine (U : X.affineOpens)
    (hI : I.ideal U = Ideal.span {(X.presheaf.map U.val.leTop.op τ)}) :
    Function.Surjective ((nativePushPullLineUnit I.subschemeι V).app U.val) ∧
    Function.Exact ((V.globalSectionsSmul τ).app U.val)
      ((nativePushPullLineUnit I.subschemeι V).app U.val) := by
  let g := I.subschemeι
  let W := g ⁻¹ᵁ U.val
  let P := (pullback g).obj V
  let : Algebra Γ(X,U.val) Γ(I.subscheme,W) := (g.app U.val).hom.toAlgebra
  let : Module Γ(X,U.val) Γ(P,W) := Module.compHom _ (algebraMap Γ(X,U.val) Γ(I.subscheme,W))
  have : IsScalarTower Γ(X,U.val) Γ(I.subscheme,W) Γ(P,W) :=
    .of_algebraMap_smul fun _ _ => rfl
  let f : Γ(V,U.val) →ₗ[Γ(X,U.val)] Γ(P,W) :=
    { toFun := g.pullbackSections V U.val
      map_add' := map_add _
      map_smul' := (g.pullbackSections V U.val).map_smulₛₗ }
  have b : IsBaseChange Γ(I.subscheme,W) f :=
    IsBaseChange.of_equiv (g.pullbackSectionsEquiv V U.property (U.property.preimage g))
      (g.pullbackSectionsEquiv_one_tmul V U.property (U.property.preimage g))
  have k := principal b (I.subschemeι_app_surjective U) ((I.ker_subschemeι_app U).trans hI)
  refine ⟨k.1, fun y => (k.2 y).trans ?_⟩
  exact exists_congr fun x => by rw [native_scalar_app_eq_smul]
end

section
/-! The principal fibre sequence for vector bundles, by exactness on the full affine basis. -/
open BiranII.NativeClosedLineDiagram BiranII.NativeBasisShortExact
open EPI.ActualPrincipalSpecialization
variable {X : Scheme.{u}} (I : X.IdealSheafData) (V : X.Modules) [V.IsQuasicoherent] (τ : Γ(X,⊤))
open TauCeti.AlgebraicGeometry
variable (hV : isFiniteLocallyFree X V)
    (hI : ∀ U : X.affineOpens, I.ideal U = Ideal.span {(X.presheaf.map U.val.leTop.op τ)})
    (hReg : ∀ U : X.affineOpens, Function.Injective (fun r : Γ(X,U.val) =>
      (X.presheaf.map U.val.leTop.op τ) * r))
include hV hI hReg

theorem sequence :
    ∃ h : V.globalSectionsSmul τ ≫ nativePushPullLineUnit I.subschemeι V = 0,
      (ShortComplex.mk (V.globalSectionsSmul τ)
        (nativePushPullLineUnit I.subschemeι V) h).ShortExact := by
  let D : X.affineOpens → X.Opens := Subtype.val
  have hD : TopologicalSpace.Opens.IsBasis (Set.range D) := by
    rw [show Set.range D = X.affineOpens from Subtype.range_coe]
    exact X.isBasis_affineOpens
  have he := fun U => affine I V τ U (hI U)
  have hz := actual_native_basis_comp_zero (V.globalSectionsSmul τ)
    (nativePushPullLineUnit I.subschemeι V) D hD (fun U => (he U).2)
  refine ⟨hz,actual_native_basis_shortExact _ D hD ?_ (fun U => (he U).2)
    (fun U => (he U).1)⟩
  intro U
  have := ((V.isFiniteLocallyFree_iff_forall_isAffineOpen).mp hV U U.property).2
  have r : IsRegular (X.presheaf.map U.val.leTop.op τ) :=
    (Commute.isRegular_iff (fun _ => mul_comm _ _)).mpr (hReg U)
  intro x y e
  apply Module.Flat.isSMulRegular_of_isRegular (M:=Γ(V,U.val)) r
  exact (native_scalar_app_eq_smul V τ U.val x).symm.trans
    (e.trans (native_scalar_app_eq_smul V τ U.val y))
end

section
/-! Multiplication by the parameter is injective on global sections with image exactly the sections vanishing along the closed fibre. -/
open BiranII.NativeClosedLineDiagram BiranII.NativeBasisShortExact
open EPI.ActualPrincipalSpecialization
variable {X : Scheme.{u}} (I : X.IdealSheafData) (V : X.Modules) [V.IsQuasicoherent] (τ : Γ(X,⊤))
open TauCeti.AlgebraicGeometry
variable (hV : isFiniteLocallyFree X V)
    (hI : ∀ U : X.affineOpens, I.ideal U = Ideal.span {(X.presheaf.map U.val.leTop.op τ)})
    (hReg : ∀ U : X.affineOpens, Function.Injective (fun r : Γ(X,U.val) =>
      (X.presheaf.map U.val.leTop.op τ) * r))
include hV hI hReg

open BiranII.NativeGroundSectionsKernel BiranII.NativePushforwardGlobalSectionsCokernel

set_option maxRecDepth 3000 in
theorem global (k : Type u) [CommRing k] [X.Over (Spec (.of k))] :
    Function.Injective (fun x : Γ(V,⊤) => τ • x) ∧
    ∀ x : Γ(V,⊤), I.subschemeι.pullbackSections V ⊤ x = 0 ↔ ∃ z, τ • z = x := by
  obtain ⟨hz,hs⟩ := sequence I V τ hV hI hReg
  let S := ShortComplex.mk (V.globalSectionsSmul τ)
    (nativePushPullLineUnit I.subschemeι V) hz
  let β := nativeActualGroundSectionsMap k (nativePushPullLineUnit I.subschemeι V)
  obtain ⟨e,he⟩ := actual_native_ground_sections_kernel k S hs
  have d (x : Γ(V,⊤)) : (e x).val = τ • x :=
    (he x).trans (globalSectionsSmul_app_top_apply V τ x)
  constructor
  · intro x y h
    exact e.injective (Subtype.ext ((d x).trans (h.trans (d y).symm)))
  intro x
  change β x = 0 ↔ _
  constructor
  · intro hx
    let z : LinearMap.ker β := ⟨x,hx⟩
    obtain ⟨y,hy⟩ := e.surjective z
    exact ⟨y,(d y).symm.trans (congrArg Subtype.val hy)⟩
  rintro ⟨y,rfl⟩
  rw [← d y]
  exact (e y).property
end

section
/-! Extract the leading term of a specified nonzero section without changing its generic line. -/
open scoped Pointwise
theorem strip [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M]
    {π : R} (hπ : ¬IsUnit π) {x : M} (hx : x ≠ 0) :
    ∃ n : ℕ, ∃ y : M, π ^ n • y = x ∧ ∀ z, π • z ≠ y := by
  by_contra! h
  have div (n : ℕ) : ∃ y : M, π ^ n • y = x := by
    induction n with
    | zero => exact ⟨x,by rw [pow_zero,one_smul]⟩
    | succ n ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨z,hz⟩ := h n y hy
      exact ⟨z,by rw [pow_succ,mul_smul,hz,hy]⟩
  have hI : Ideal.span {π} ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hπ
  apply hx
  change x ∈ (⊥ : Submodule R M)
  rw [← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ hI,Submodule.mem_iInf]
  intro n
  obtain ⟨y,hy⟩ := div n
  rw [Ideal.span_singleton_pow,Submodule.ideal_span_singleton_smul]
  exact ⟨y,Submodule.mem_top,hy⟩
end

section
/-! Every nonzero integral section on a proper flat power-series family admits primitive reduction in its own generic line. -/
open TauCeti.AlgebraicGeometry BiranII.NativeFormalClosedFibreAffine
variable {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of (PowerSeries K)))] [Flat (Y ↘ Spec (.of (PowerSeries K)))]
    (V : Y.Modules) [V.IsFinitePresentation] (hV : isFiniteLocallyFree Y V)
include hV

set_option maxRecDepth 3000 in
theorem closed_kernel :
    Function.Injective (fun x : Γ(V,⊤) => (PowerSeries.X : (PowerSeries K)) • x) ∧
    ∀ x : Γ(V,⊤), (CategoryTheory.Limits.pullback.fst (Y ↘ Spec (.of (PowerSeries K))) (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))))).ker.subschemeι.pullbackSections V ⊤ x = 0 ↔
      ∃ z, (PowerSeries.X : (PowerSeries K)) • z = x := by
  let τ := baseRingToGlobalSections (PowerSeries K) Y (PowerSeries.X : (PowerSeries K))
  have h := global (CategoryTheory.Limits.pullback.fst (Y ↘ Spec (.of (PowerSeries K))) (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))))).ker V τ hV (actual_native_DVR_closed_fibre_ideal K)
    (actual_native_DVR_flat_parameter_regular K) (PowerSeries K)
  have e (z : Γ(V,⊤)) : (PowerSeries.X : (PowerSeries K)) • z = τ • z :=
    base_smul_globalSections (PowerSeries K) Y V PowerSeries.X z
  simp_rw [e]
  exact h

theorem leading [IsProper (Y ↘ Spec (.of (PowerSeries K)))] {x : Γ(V,⊤)} (hx : x ≠ 0) :
    ∃ n : ℕ, ∃ z : Γ(V,⊤), (PowerSeries.X : (PowerSeries K)) ^ n • z = x ∧
      (CategoryTheory.Limits.pullback.fst (Y ↘ Spec (.of (PowerSeries K))) (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))))).ker.subschemeι.pullbackSections V ⊤ z ≠ 0 := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of (PowerSeries K)))
  have := finite_cohomology_of_isProper (PowerSeries K) V 0
  have : Module.Finite (PowerSeries K) Γ(V,⊤) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv (PowerSeries K) Y V)
  have hπ : ¬IsUnit (PowerSeries.X : (PowerSeries K)) := by
    intro h
    simpa using h.map PowerSeries.constantCoeff
  obtain ⟨n,z,hz,hn⟩ := strip hπ hx
  refine ⟨n,z,hz,fun h => ?_⟩
  obtain ⟨y,hy⟩ := ((closed_kernel V hV).2 z).mp h
  exact hn y hy
end

section
/-! A primitive representative remains nonzero on any cartesian presentation of the special fibre. -/
open TauCeti.AlgebraicGeometry BiranII.NativeFormalClosedFibreAffine
variable {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of (PowerSeries K)))] [Flat (Y ↘ Spec (.of (PowerSeries K)))]
    (V : Y.Modules) [V.IsFinitePresentation] (hV : isFiniteLocallyFree Y V)
include hV
open Scheme.IdealSheafData

theorem special [IsProper (Y ↘ Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ Y} {v : C ⟶ Spec (.of K)}
    (a : IsPullback i v (Y ↘ Spec (.of (PowerSeries K))) (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
    {x : Γ(V,⊤)} (hx : x ≠ 0) :
    ∃ n : ℕ, ∃ z : Γ(V,⊤), (PowerSeries.X : (PowerSeries K)) ^ n • z = x ∧
      i.pullbackSections V ⊤ z ≠ 0 := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))) :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  let I := (CategoryTheory.Limits.pullback.fst (Y ↘ Spec (.of (PowerSeries K))) (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))))).ker
  have e : I = i.ker :=
    (ker_eq_comap_of_isPullback (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))))
      (IsPullback.of_hasPullback (Y ↘ Spec (.of (PowerSeries K))) (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))).trans
      (ker_eq_comap_of_isPullback (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))) a).symm
  obtain ⟨n,z,hz,h0⟩ := leading (K:=K) V hV hx
  refine ⟨n,z,hz,fun h => h0 ?_⟩
  change I.subschemeι.pullbackSections V ⊤ z = 0
  have : IsClosedImmersion i := MorphismProperty.of_isPullback a.flip inferInstance
  let r := IsClosedImmersion.lift i I.subschemeι (e.ge.trans I.ker_subschemeι.ge)
  have hr : r ≫ i = I.subschemeι := IsClosedImmersion.lift_fac _ _ _
  rw [← hr]
  apply (ConcreteCategory.bijective_of_isIso (((pullbackComp r i).inv.app V).app ((r ≫ i) ⁻¹ᵁ ⊤))).injective
  rw [i.pullbackSections_comp V ⊤ r z,h,map_zero,map_zero]
  rfl
end

section
/-! Every generic section of a quasi-coherent module on a qcqs family extends after clearing one scalar denominator. -/
open Opposite
open scoped nonZeroDivisors
variable {A L : Type u} [CommRing A] [IsDomain A] [Field L] [Algebra A L] [IsFractionRing A L]
    {X Y : Scheme.{u}} [X.Over (Spec (.of A))] [Y.Over (Spec (.of L))]
    [CompactSpace X] [QuasiSeparatedSpace X] (V : X.Modules) [V.IsQuasicoherent]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of A))
      (Spec.map (CommRingCat.ofHom (algebraMap A L))))
include H

set_option maxRecDepth 3000 in
theorem clear (y : Γ((pullback g).obj V,⊤)) :
    ∃ (z : Γ(V,⊤)) (r : A), r ≠ 0 ∧
      algebraMap A L r • y = g.pullbackSections V ⊤ z ∧
      ∀ (t : A) (x : Γ(V,⊤)), g.pullbackSections V ⊤ (t • x) =
        algebraMap A L t • (show Γ((pullback g).obj V,⊤) from g.pullbackSections V ⊤ x) := by
  let N := (pullback g).obj V
  let : Algebra A Γ(X,⊤) :=
    ((X.baseRingToStructurePresheaf A).app (op ⊤)).hom.toAlgebra
  let : ∀ W : Y.Opens, Algebra L Γ(Y,W) :=
    fun W => ((Y.baseRingToStructurePresheaf L).app (op W)).hom.toAlgebra
  let : Module A Γ(V,⊤) := Module.compHom _ ((X.baseRingToStructurePresheaf A).app (op ⊤)).hom
  have : IsScalarTower A Γ(X,⊤) Γ(V,⊤) := .of_algebraMap_smul fun _ _ => rfl
  let : ∀ W : Y.Opens, Module L Γ(N,W) := fun W =>
    Module.compHom _ ((Y.baseRingToStructurePresheaf L).app (op W)).hom
  have : ∀ W : Y.Opens, IsScalarTower L Γ(Y,W) Γ(N,W) :=
    fun _ => .of_algebraMap_smul fun _ _ => rfl
  let : ∀ W : Y.Opens, Module A Γ(N,W) := fun _ => Module.compHom _ (algebraMap A L)
  have : ∀ W : Y.Opens, IsScalarTower A L Γ(N,W) :=
    fun _ => .of_algebraMap_smul fun _ _ => rfl
  let f : Γ(V,⊤) →ₗ[A] Γ(N,⊤) := g.pullbackSectionsBaseLinear V ⊤ H.toCommSq
  have : Module.Flat A L := IsLocalization.flat L A⁰
  have h : IsBaseChange L f :=
    g.isBaseChange_pullbackSections_of_isQuasiSeparated V H isCompact_univ isQuasiSeparated_univ
  have : IsLocalizedModule A⁰ f := (isLocalizedModule_iff_isBaseChange A⁰ L f).mpr h
  obtain ⟨⟨z,r⟩,hr⟩ := IsLocalizedModule.surj A⁰ f y
  refine ⟨z,r,mem_nonZeroDivisors_iff_ne_zero.mp r.property,?_,?_⟩
  · rw [base_smul_globalSections_eq_baseRingToStructurePresheaf_smul]
    exact hr
  intro t x
  rw [base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
    base_smul_globalSections_eq_baseRingToStructurePresheaf_smul]
  exact f.map_smul t x
end

section
/-! Every nonzero generic section of a vector bundle on a proper flat family has an integral representative with nonzero special restriction, up to one nonzero scalar. -/
open TauCeti.AlgebraicGeometry BiranII.NativeFormalClosedFibreAffine
variable {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of (PowerSeries K)))] [Flat (Y ↘ Spec (.of (PowerSeries K)))]
    (V : Y.Modules) [V.IsFinitePresentation] (hV : isFiniteLocallyFree Y V)
include hV
open Scheme.IdealSheafData
variable [IsProper (Y ↘ Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ Y} {v : C ⟶ Spec (.of K)}
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    {U : Scheme.{u}} [U.Over (Spec (.of L))] {g : U ⟶ Y}
    (a : IsPullback i v (Y ↘ Spec (.of (PowerSeries K))) (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
    (b : IsPullback g (U ↘ Spec (.of L)) (Y ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
include a b

attribute [local instance 2100] EuclideanDomain.toNontrivial
set_option maxRecDepth 3000 in
theorem ray {y : Γ((pullback g).obj V,⊤)} (hy : y ≠ 0) :
    ∃ (z : Γ(V,⊤)) (c : L), c ≠ 0 ∧ g.pullbackSections V ⊤ z = c • y ∧
      i.pullbackSections V ⊤ z ≠ 0 := by
  have : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ Spec (.of (PowerSeries K)))
  obtain ⟨x,r,hr,e,h⟩ := clear V b y
  have hi := IsFractionRing.injective (PowerSeries K) L
  have hr' := (map_ne_zero_iff _ hi).mpr hr
  have hx : x ≠ 0 := by
    rintro rfl
    exact smul_ne_zero hr' hy (e.trans (map_zero _))
  obtain ⟨n,z,hz,hn⟩ := special V hV a hx
  let t := (PowerSeries.X : (PowerSeries K)) ^ n
  have ht : algebraMap (PowerSeries K) L t ≠ 0 :=
    (map_ne_zero_iff _ hi).mpr (pow_ne_zero _ PowerSeries.X_ne_zero)
  refine ⟨z,(algebraMap (PowerSeries K) L t)⁻¹ * algebraMap (PowerSeries K) L r,
    mul_ne_zero (inv_ne_zero ht) hr',?_,hn⟩
  rw [mul_smul,e,← hz,h]
  exact (inv_smul_smul₀ ht (show Γ((pullback g).obj V,⊤) from g.pullbackSections V ⊤ z)).symm
end

end
end EPI.FastChain.Specialization
