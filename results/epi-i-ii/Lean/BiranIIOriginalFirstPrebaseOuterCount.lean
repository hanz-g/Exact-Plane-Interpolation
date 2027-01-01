import BiranIIOriginalFirstPrebaseExceptionalPairwiseDisjoint
import BiranIIOriginalFirstPrebaseExceptionalLabelKernel
import BiranIIOriginalFirstWeightedVerticalGlobalAtlas
import BiranIINativeFixedOuterCountSections

/-! The literal old attaching curves on the original first strict
component are exactly the closed ideals obtained by restricting the
original weighted-vertical label ideals. No different surface,
coordinate trivialization or marked roster is inserted. -/
namespace BiranII.OriginalFirstPrebaseOuterCount
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)


open BiranII.OriginalFirstPrebaseExceptionalFibre

open BiranII.OriginalFirstPrebaseStrictSurfaceImage

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)

open BiranII.OriginalFirstPrebaseExceptionalSupport

open BiranII
open BiranII.OriginalFirstPrebaseExceptionalPairwiseDisjoint BiranII.OriginalFirstPrebaseExceptionalLabelKernel
open BiranII.OriginalFirstWeightedVerticalGlobalAtlas
open BiranII.NativeFixedOuterCountSections BiranII.NativeCentralFixedOuterLayerMap
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.NativeCofinalSiteTensorFrame
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open EPI.ActualNativeFrameTransport
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem actual_original_first_prebase_outer_count_inputs
    [Fintype ι] [DecidableEq ι]
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) (weight : ι → ℕ) :
    let s : Finset ι := Finset.univ
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let Jstr : (Zb).IdealSheafData := (U.ι ≫ m₀).ker
    let Jreal (i : ι) := Jstr.comap (emb i)
    let Jw : (Zb).IdealSheafData := ∏ b ∈ s, ((mark b).ker.comap proj) ^ weight b
    let toY : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
    let u := Jstr.subschemeι ≫ toY
    let Mpre : Jstr.subscheme.Modules := siteTensor
      ((Scheme.Modules.pullback u).obj D₀)
      ((Scheme.Modules.pullback Jstr.subschemeι).obj Jw.sheaf)
    ∀ (r : ∀ i, (Jreal i).subscheme ⟶ Jstr.subscheme)
      (_hPB : ∀ i, IsPullback (Jreal i).subschemeι (r i) (emb i) Jstr.subschemeι),
    let J (i : ι) : Jstr.subscheme.IdealSheafData :=
      ((mark i).ker.comap proj).comap Jstr.subschemeι
    HasNativeCofinalFrames Mpre ∧
      (∀ i, ∃ a : (Jreal i).subscheme ≅ (J i).subscheme,
        a.hom ≫ (J i).subschemeι = r i) ∧
      Pairwise (fun i j => Disjoint ((J i).support : Set ↥Jstr.subscheme)
        ((J j).support : Set ↥Jstr.subscheme)) := by
  classical
  intro s U Jstr Jreal Jw toY u Mpre r hPB
  let J (i : ι) : Jstr.subscheme.IdealSheafData :=
    ((mark i).ker.comap proj).comap Jstr.subschemeι
  have hEmb (i : ι) : IsClosedImmersion (emb i) := by
    let _ : IsClosedImmersion (pullback.fst uY (p i)) :=
      actual_original_first_prebase_exceptional_fibre_closed
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) i
    let _ : IsClosedImmersion m₀ :=
      actual_original_first_prebase_absolute_cut_closed
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns)
    infer_instance
  let _ : ∀ i, IsClosedImmersion (emb i) := hEmb
  have hClosed (i : ι) : IsClosedImmersion (r i) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (hPB i) (hEmb i)
  let _ : ∀ i, IsClosedImmersion (r i) := hClosed
  have hKey (i : ι) : (r i).ker = J i := by
    let H := (hPB i).flip
    calc
      (r i).ker = (pullback.fst Jstr.subschemeι (emb i)).ker := by
        rw [← H.isoPullback_hom_fst,Scheme.Hom.ker_comp_of_isIso]
      _ = ((emb i).ker).comap Jstr.subschemeι :=
        Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (emb i) Jstr.subschemeι
      _ = J i := congrArg (fun L : (Zb).IdealSheafData => L.comap Jstr.subschemeι)
        (actual_original_first_prebase_exceptional_label_kernel
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i)
  have hIso (i : ι) : ∃ a : (Jreal i).subscheme ≅ (J i).subscheme,
      a.hom ≫ (J i).subschemeι = r i := by
    let l : (J i).subscheme ⟶ Jstr.subscheme := (J i).subschemeι
    have hk : (r i).ker = l.ker := (hKey i).trans
      (Scheme.IdealSheafData.ker_subschemeι (J i)).symm
    let a := IsClosedImmersion.lift l (r i) hk.ge
    have ha : a ≫ l = r i := IsClosedImmersion.lift_fac l (r i) hk.ge
    let _ : IsIso a := IsClosedImmersion.isIso_of_ker_eq (r i) l a ha hk
    exact ⟨asIso a,ha⟩
  have hD : Pairwise (fun i j => Disjoint ((J i).support : Set ↥Jstr.subscheme)
      ((J j).support : Set ↥Jstr.subscheme)) := by
    intro i j hij
    have hi : J i = ((emb i).ker).comap Jstr.subschemeι :=
      (congrArg (fun L : (Zb).IdealSheafData => L.comap Jstr.subschemeι)
        (actual_original_first_prebase_exceptional_label_kernel
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i)).symm
    have hj : J j = ((emb j).ker).comap Jstr.subschemeι :=
      (congrArg (fun L : (Zb).IdealSheafData => L.comap Jstr.subschemeι)
        (actual_original_first_prebase_exceptional_label_kernel
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) j)).symm
    rw [hi,hj,Scheme.IdealSheafData.support_comap,Scheme.IdealSheafData.support_comap]
    exact Set.disjoint_left.mpr (fun z hz hz' =>
      Set.disjoint_left.mp (actual_original_first_prebase_exceptional_supports_disjoint
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) i j hij.symm) hz hz')
  have hJw := actual_original_first_weighted_vertical_global_atlas
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) s weight
  have hM : HasNativeCofinalFrames Mpre :=
    actual_site_tensor_has_native_cofinal_frames ((Scheme.Modules.pullback u).obj D₀)
      ((Scheme.Modules.pullback Jstr.subschemeι).obj Jw.sheaf)
      (pullback_hasNativeCofinalFrames u D₀ hD₀)
      (pullback_hasNativeCofinalFrames Jstr.subschemeι Jw.sheaf
        (ideal_hasNativeCofinalFrames Jw hJw))
  exact ⟨hM,hIso,hD⟩

theorem actual_original_first_prebase_outer_count_sections
    [Fintype ι] [DecidableEq ι] [Infinite k]
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) (weight : ι → ℕ) :
    let s : Finset ι := Finset.univ
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let Jstr : (Zb).IdealSheafData := (U.ι ≫ m₀).ker
    let Jreal (i : ι) := Jstr.comap (emb i)
    let Jw : (Zb).IdealSheafData := ∏ b ∈ s, ((mark b).ker.comap proj) ^ weight b
    let toY : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
    let u := Jstr.subschemeι ≫ toY
    let base (i : ι) := (Jreal i).subschemeι ≫ pullback.snd uY (p i)
    let Mpre : Jstr.subscheme.Modules := siteTensor
      ((Scheme.Modules.pullback u).obj D₀)
      ((Scheme.Modules.pullback Jstr.subschemeι).obj Jw.sheaf)
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := ⟨u ≫ π⟩
    ∀ (hFin : Module.Finite k Γ(Mpre,⊤))
      (r : ∀ i, (Jreal i).subscheme ⟶ Jstr.subscheme)
      (w : ∀ i, (Jreal i).subscheme ≅ Proj (attachingGrading k))
      (e : ∀ i, (Scheme.Modules.pullback (r i)).obj Mpre ≅
        (Scheme.Modules.pullback (w i).hom).obj (Proj.twistingSheaf (attachingGrading k) (weight i : ℤ)))
      (_hPB : ∀ i, IsPullback (Jreal i).subschemeι (r i) (emb i) Jstr.subschemeι)
      (hBase : ∀ i, r i ≫ u = base i ≫ p i)
      (hW : ∀ i, (w i).hom ≫ Proj.toSpecCoeff (R := k) (attachingGrading k) = base i),
    let _ : Module.Finite k Γ(Mpre,⊤) := hFin
    let _ : ∀ i, (Jreal i).subscheme.Over (Spec (CommRingCat.of k)) := fun i => ⟨base i⟩
    let _ : ∀ i, (r i).IsOver (Spec (CommRingCat.of k)) := fun i => ⟨by
      change r i ≫ u ≫ π = base i
      rw [← Category.assoc,hBase i,Category.assoc,hbase,Category.comp_id]⟩
    let q (i : ι) : Γ(Mpre,⊤) →ₗ[k] BiranII.Layer k (weight i) :=
      nativeFixedOldAttachingLayerMap k (r i) Mpre (weight i) (w i) (hW i) (e i)
    ∀ T : Finset ι,
      outerCount q T = (Module.finrank k Γ(siteTensor Mpre
        (∏ i ∈ T, ((mark i).ker.comap proj).comap Jstr.subschemeι).sheaf,⊤) : ℤ) := by
  classical
  intro s U Jstr Jreal Jw toY u base Mpre overY overJ hFin r w e hPB hBase hW
    finM overR overMap q T
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := overJ
  let _ : Module.Finite k Γ(Mpre,⊤) := finM
  let _ : ∀ i, (Jreal i).subscheme.Over (Spec (CommRingCat.of k)) := overR
  let _ : ∀ i, (r i).IsOver (Spec (CommRingCat.of k)) := overMap
  let J (i : ι) : Jstr.subscheme.IdealSheafData :=
    ((mark i).ker.comap proj).comap Jstr.subschemeι
  obtain ⟨hM,hIso,hD⟩ := actual_original_first_prebase_outer_count_inputs
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) D₀ hD₀ weight r hPB
  choose a ha using hIso
  exact actual_native_fixed_outer_count_sections k (fun i => (Jreal i).subscheme) r Mpre hM
    weight w hW e J a ha hD T

end
end BiranII.OriginalFirstPrebaseOuterCount
