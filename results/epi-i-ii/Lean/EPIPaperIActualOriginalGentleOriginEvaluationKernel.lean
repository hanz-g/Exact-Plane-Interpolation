import EPIPaperIActualNativeCartierSectionTensorKernel
import EPIPaperIActualOriginalGentleDegreeThreeProjectiveMap

/-! The actual relative origin on the same gentle curve: equivalence of its section test
with the native zero ideal, and generation by the very same degree-two/degree-three sections
whose original central zero point evaluations are nonzero. No independent x or y is chosen. -/
namespace EPI.NativeCartierSection
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped AlgebraicGeometry
open TopologicalSpace
open Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.Hartogs
open EPI.NativeCartierSection
universe u
variable {X Y : Scheme.{u}}

theorem actual_native_origin_ideal_section_factor
    (I : X.IdealSheafData) (p : X ⟶ Y) (O : Y ⟶ X)
    (hf : IsIso (I.subschemeι ≫ p)) (hO : O ≫ p = 𝟙 Y) (hk : O.ker = I) :
    ∃ r : Y ⟶ I.subscheme, r ≫ I.subschemeι = O ∧ (I.subschemeι ≫ p) ≫ O = I.subschemeι := by
  let f₀ := I.subschemeι ≫ p
  let _ : IsIso f₀ := hf
  have hLe : I.subschemeι.ker ≤ O.ker := (I.ker_subschemeι.trans hk.symm).le
  let r := IsClosedImmersion.lift I.subschemeι O hLe
  have hr : r ≫ I.subschemeι = O := IsClosedImmersion.lift_fac _ _ _
  have hrf : r ≫ f₀ = 𝟙 Y := by
    change r ≫ I.subschemeι ≫ p = _
    rw [← Category.assoc,hr,hO]
  have hfr : f₀ ≫ r = 𝟙 I.subscheme := by
    apply (cancel_mono f₀).mp
    rw [Category.assoc,hrf,Category.comp_id,Category.id_comp]
  refine ⟨r,hr,?_⟩
  change f₀ ≫ O = I.subschemeι
  rw [← hr,← Category.assoc,hfr,Category.id_comp]

theorem actual_native_cartier_origin_tensor_kernel
    (L N : InvertibleSheaf X) (z : Γ(L.obj,⊤))
    (p : X ⟶ Y) (O : Y ⟶ X)
    (hI : (L.zeroIdealSheaf z).IsEffectiveCartier)
    (hf : IsIso ((L.zeroIdealSheaf z).subschemeι ≫ p))
    (hO : O ≫ p = 𝟙 Y) (hk : O.ker = L.zeroIdealSheaf z)
    (w : Γ(L.obj ⊗ N.obj,⊤)) :
    O.pullbackSections (L.obj ⊗ N.obj) ⊤ w = 0 ↔
      ∃! x : Γ(N.obj,⊤), tmulRight L.obj x z = w := by
  let I := L.zeroIdealSheaf z
  let Q : X.Modules := L.obj ⊗ N.obj
  let f₀ := I.subschemeι ≫ p
  obtain ⟨r,hr,hFact⟩ := actual_native_origin_ideal_section_factor I p O hf hO hk
  have hEq : O.pullbackSections Q ⊤ w = 0 ↔ I.subschemeι.pullbackSections Q ⊤ w = 0 := by
    constructor
    · intro h
      apply (EPI.Incidence.Coble.Hartogs.comp_zero f₀ O hFact Q w).mp
      rw [h]
      exact (f₀.pullbackSections _ ⊤).map_zero
    · intro h
      apply (EPI.Incidence.Coble.Hartogs.comp_zero r I.subschemeι hr Q w).mp
      rw [h]
      exact (r.pullbackSections _ ⊤).map_zero
  exact hEq.trans (actual_native_cartier_section_tensor_kernel L N z hI w)

theorem actual_native_trait_origin_generator_of_central
    (k : Type u) [Field k] {F : Scheme.{u}}
    (p : X ⟶ Spec (.of (PowerSeries k))) (O : Spec (.of (PowerSeries k)) ⟶ X)
    (j : F ⟶ X) (p₀ : F ⟶ Spec (.of k))
    (H : IsPullback j p₀ p (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=k)))))
    (I : X.IdealSheafData) (hf : IsIso (I.subschemeι ≫ p))
    (hO : O ≫ p = 𝟙 _) (hk : O.ker = I)
    (P : InvertibleSheaf X) (x : Γ(P.obj,⊤))
    (hx : (I.comap j).subschemeι.pullbackSections ((Scheme.Modules.pullback j).obj P.obj) ⊤
      (j.pullbackSections P.obj ⊤ x) ≠ 0) :
    let B : InvertibleSheaf (Spec (.of (PowerSeries k))) := (InvertibleSheaf.pullback O).obj P
    @Scheme.Modules.nonvanishingLocus (Spec (.of (PowerSeries k))) B.obj B.property
      ⊤ (O.pullbackSections P.obj ⊤ x) = ⊤ ∧
    Function.Bijective (fun r : PowerSeries k =>
      O.pullbackSections P.obj ⊤ (EPI.Incidence.Coble.Hartogs.scalar X p r • x)) := by
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=k)))
  let f₀ := I.subschemeι ≫ p
  let J := I.comap j
  let r₀ := J.subschemeι ≫ p₀
  let a₀ := subschemeMap J I j (I.le_map_comap j)
  have H₀ : IsPullback a₀ r₀ f₀ c := I.isPullback_subschemeMap_comap p H
  obtain ⟨_,_,hInv'⟩ := actual_native_origin_ideal_section_factor I p O hf hO hk
  have hInv : f₀ ≫ O = I.subschemeι := hInv'
  have hFact : r₀ ≫ (c ≫ O) = J.subschemeι ≫ j := calc
    _ = (r₀ ≫ c) ≫ O := (Category.assoc r₀ c O).symm
    _ = (a₀ ≫ f₀) ≫ O := congrArg (fun f => f ≫ O) H₀.w.symm
    _ = a₀ ≫ I.subschemeι := by rw [Category.assoc,hInv]
    _ = _ := subschemeMap_subschemeι J I j (I.le_map_comap j)
  have hComposed : (J.subschemeι ≫ j).pullbackSections P.obj ⊤ x ≠ 0 :=
    fun hzero => hx ((EPI.Incidence.Coble.Hartogs.comp_zero J.subschemeι j rfl P.obj x).mpr hzero)
  have hNonzero : c.pullbackSections ((Scheme.Modules.pullback O).obj P.obj) ⊤
      (O.pullbackSections P.obj ⊤ x) ≠ 0 := by
    intro h
    have hz' : (c ≫ O).pullbackSections P.obj ⊤ x = 0 :=
      (EPI.Incidence.Coble.Hartogs.comp_zero c O rfl P.obj x).mp h
    have hz'' : r₀.pullbackSections ((Scheme.Modules.pullback (c ≫ O)).obj P.obj) ⊤
        ((c ≫ O).pullbackSections P.obj ⊤ x) = 0 := by
      rw [hz']
      exact (r₀.pullbackSections _ ⊤).map_zero
    exact hComposed ((EPI.Incidence.Coble.Hartogs.comp_zero r₀ (c ≫ O) hFact P.obj x).mp hz'')
  let B : InvertibleSheaf (Spec (.of (PowerSeries k))) := (InvertibleSheaf.pullback O).obj P
  let Bc : InvertibleSheaf (Spec (.of k)) := (InvertibleSheaf.pullback c).obj B
  let xO : Γ(B.obj,⊤) := O.pullbackSections P.obj ⊤ x
  let xc : Γ(Bc.obj,⊤) := c.pullbackSections B.obj ⊤ xO
  have hxc : xc ≠ 0 := hNonzero
  have hNonempty : Bc.obj.nonvanishingLocus xc ≠ ⊥ := by
    intro hh
    exact hxc ((Scheme.Modules.nonvanishingLocus_eq_bot_iff xc).mp hh)
  obtain ⟨u,hu⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hNonempty
  have hu' : u ∈ c ⁻¹ᵁ B.obj.nonvanishingLocus xO := by
    rw [← c.nonvanishingLocus_pullbackSections xO]
    exact hu
  have hcu : c u = IsLocalRing.closedPoint (PowerSeries k) := by
    rw [show u = IsLocalRing.closedPoint k from Subsingleton.elim _ _]
    exact EPI.Incidence.Coble.TwoWeights.Branch.centre_image (S := k)
  have hClosed : IsLocalRing.closedPoint (PowerSeries k) ∈ B.obj.nonvanishingLocus xO := by
    rw [← hcu]
    exact hu'
  have hTop : B.obj.nonvanishingLocus xO = ⊤ := IsLocalRing.closed_point_mem_iff.mp hClosed
  have hComp : p.appTop ≫ O.appTop = 𝟙 _ :=
    (Scheme.Hom.comp_appTop O p).symm.trans
      ((congrArg Scheme.Hom.appTop hO).trans Scheme.Hom.id_appTop)
  refine ⟨hTop,?_⟩
  have hRead (r : PowerSeries k) :
      O.pullbackSections P.obj ⊤ (EPI.Incidence.Coble.Hartogs.scalar X p r • x) =
        (Scheme.ΓSpecIso (.of (PowerSeries k))).inv r • xO := by
    change EPI.Incidence.Coble.Hartogs.pullTop O P.obj
      (p.appTop ((Scheme.ΓSpecIso (.of (PowerSeries k))).inv r) • x) = _
    rw [EPI.Incidence.Coble.Hartogs.pullTop_smul]
    exact congrArg (fun b : Γ(Spec (.of (PowerSeries k)),⊤) => b • xO)
      (ConcreteCategory.congr_hom hComp ((Scheme.ΓSpecIso (.of (PowerSeries k))).inv r))
  rw [show (fun r : PowerSeries k =>
      O.pullbackSections P.obj ⊤ (EPI.Incidence.Coble.Hartogs.scalar X p r • x)) =
      (fun r : PowerSeries k => (Scheme.ΓSpecIso (.of (PowerSeries k))).inv r • xO)
      from funext hRead]
  exact (show Function.Bijective (fun r : Γ(Spec (.of (PowerSeries k)),⊤) => r • xO) from
    ⟨Scheme.Modules.injective_smul_of_le_nonvanishingLocus hTop.ge,
      Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hTop.ge⟩).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (PowerSeries k))).inv)

end
end EPI.NativeCartierSection

namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped AlgebraicGeometry TensorProduct Matrix
open TopologicalSpace
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict Old)
open EPI.Incidence.Coble.RulingPoint (Diagram)
open EPI.Incidence.Coble.CurveEuler (curveMap)
open EPI.Incidence.Coble.Thickness (diskMap baseMap)
open EPI.ActualNormalConnecting (conormalBundle overClosed)
open EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry.Scheme.Modules
attribute [local instance] Hartogs.over overClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativePushforwardGlobalSectionsCokernel
universe u
attribute [local instance 2100] Field.toCommRing
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {μ : Geometric K} {V : Cover T (μ • s)}
variable {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

attribute [local instance] CurveEuler.groundOver
open EPI.Incidence.Coble.SpecialUnion (oldIdeal gentleJoin special)
open EPI.Incidence.Coble.Thickness (SmoothingData)

open EPI.Incidence.Coble.OldNodes (star)

variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}


open EPI.NativeCartierSection

theorem actual_original_gentle_origin_kernel_and_degree_three_generators
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    (z : Γ((actualOriginalGentleConormalBundle a h).obj,⊤))
    (hf : IsIso (((actualOriginalGentleConormalBundle a h).zeroIdealSheaf z).subschemeι ≫
      baseMap (gentleStrict V t) (diskMap V t)))
    (hI : ((actualOriginalGentleConormalBundle a h).zeroIdealSheaf z).IsRelativeEffectiveCartier
      (baseMap (gentleStrict V t) (diskMap V t)))
    (O : Spec (.of (PowerSeries K)) ⟶ (gentleStrict V t).subscheme)
    (hO : O ≫ baseMap (gentleStrict V t) (diskMap V t) = 𝟙 _)
    (hk : O.ker = (actualOriginalGentleConormalBundle a h).zeroIdealSheaf z)
    (x : Γ(((actualOriginalGentleConormalBundle a h).objTensorPow 2).obj,⊤))
    (hx : let M := actualOriginalGentleConormalBundle a h
          let j := actualGentleCentralToTotal V t
          let I := M.zeroIdealSheaf z
          let P := M.objTensorPow 2
          (I.comap j).subschemeι.pullbackSections ((Scheme.Modules.pullback j).obj P.obj) ⊤
            (j.pullbackSections P.obj ⊤ x) ≠ 0)
    (y : Γ(((actualOriginalGentleConormalBundle a h).objTensorPow 3).obj,⊤))
    (hy : let M := actualOriginalGentleConormalBundle a h
          let j := actualGentleCentralToTotal V t
          let I := M.zeroIdealSheaf z
          let P := M.objTensorPow 3
          (I.comap j).subschemeι.pullbackSections ((Scheme.Modules.pullback j).obj P.obj) ⊤
            (j.pullbackSections P.obj ⊤ y) ≠ 0) :
    let D := gentleStrict V t
    let M := actualOriginalGentleConormalBundle a h
    let p := baseMap D (diskMap V t)
    (∀ n : ℕ, ∀ w : Γ((M.objTensorPow (n+1)).obj,⊤),
      O.pullbackSections (M.objTensorPow (n+1)).obj ⊤ w = 0 ↔
        ∃! q : Γ((M.objTensorPow n).obj,⊤), tmulRight M.obj q z = w) ∧
    Function.Bijective (fun r : PowerSeries K =>
      O.pullbackSections (M.objTensorPow 2).obj ⊤ (Hartogs.scalar D.subscheme p r • x)) ∧
    Function.Bijective (fun r : PowerSeries K =>
      O.pullbackSections (M.objTensorPow 3).obj ⊤ (Hartogs.scalar D.subscheme p r • y)) := by
  intro D M p
  let F := gentleStrict V t ⊔ SpecialUnion.special V t
  let _ : F.subscheme.Over (Spec (.of K)) :=
    ⟨F.subschemeι ≫ (alphaActualSecondCenter V t).blowup ↘ Spec (.of K)⟩
  let j := actualGentleCentralToTotal V t
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
  have H : IsPullback j (F.subscheme ↘ Spec (.of K)) p c :=
    CurveEuler.central_square (e := rfl) data.central D
  refine ⟨?_,?_,?_⟩
  · intro n w
    exact actual_native_cartier_origin_tensor_kernel M (M.objTensorPow n) z p O
      hI.isEffectiveCartier hf hO hk w
  · exact (actual_native_trait_origin_generator_of_central K p O j
      (F.subscheme ↘ Spec (.of K)) H (M.zeroIdealSheaf z) hf hO hk (M.objTensorPow 2) x hx).2
  · exact (actual_native_trait_origin_generator_of_central K p O j
      (F.subscheme ↘ Spec (.of K)) H (M.zeroIdealSheaf z) hf hO hk (M.objTensorPow 3) y hy).2

end
end EPI.Incidence.Coble.ActualSecondGeometry
