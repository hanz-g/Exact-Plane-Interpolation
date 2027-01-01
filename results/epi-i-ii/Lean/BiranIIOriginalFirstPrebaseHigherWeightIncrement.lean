import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import BiranIIOriginalFirstPrebaseExceptionalPairwiseDisjoint
import BiranIIOriginalFirstPrebaseExceptionalLabelKernel
import BiranIINativeFixedOuterCountSections
import BiranIIOriginalFirstPrebaseFixedStrictSeamLine
import BiranIIOriginalFirstPrebaseStrictVerticalIdeal
import BiranIINativeOldWeightedLineShift
import BiranIINativeRetainedExceptionalHigherIncrement

/-! On the very same actual original first strict surface, increasing
one nonnegative exceptional weight by one preserves all higher
cohomology (degrees d+2). The original fixed strict seam is the
literal retained exceptional line, and the original weighted product
is identified through the already verified native shift. No all-degree
blowup pullback theorem is assumed. -/
namespace BiranII.OriginalFirstPrebaseHigherWeightIncrement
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


open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstPrebaseFixedStrictSeamLine
open BiranII.OriginalFirstPrebaseStrictVerticalIdeal
open BiranII.NativeOldWeightedLineShift BiranII.NativeRetainedExceptionalHigherIncrement
open EPI.ActualNativeRegularIdealPullback
open TauCeti.AlgebraicGeometry.Scheme.Modules

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

def OldWeightedHigherIncrementResult
    (k : Type u) [Field k] {X : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    (Mnew Mold : X.Modules) (d : ℕ) : Prop :=
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  Nonempty (Cohomology Mnew (d+2) ≃ₗ[k] Cohomology Mold (d+2))

theorem actual_original_first_prebase_higher_weight_increment
    [Fintype ι] [DecidableEq ι] [IsIntegral Y]
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) (weight : ι → ℕ)
    (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    (i : ι) (d : ℕ) :
    let s : Finset ι := Finset.univ
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let Jstr : (Zb).IdealSheafData := (U.ι ≫ m₀).ker
    let _Jreal := Jstr.comap (emb i)
    let Jw : (Zb).IdealSheafData := ∏ b ∈ s, ((mark b).ker.comap proj) ^ weight b
    let weight' (b : ι) := weight b + if b = i then 1 else 0
    let Jw' : (Zb).IdealSheafData := ∏ b ∈ s, ((mark b).ker.comap proj) ^ weight' b
    let toY : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
    let u := Jstr.subschemeι ≫ toY
    let D := (Scheme.Modules.pullback u).obj D₀
    let Mpre := siteTensor D ((Scheme.Modules.pullback Jstr.subschemeι).obj Jw.sheaf)
    let Mnew := siteTensor D ((Scheme.Modules.pullback Jstr.subschemeι).obj Jw'.sheaf)
    OldWeightedHigherIncrementResult k (u ≫ π) Mnew Mpre d := by
  classical
  intro s U Jstr Jreal Jw weight' Jw' toY u D Mpre Mnew
  let j : Jstr.subscheme ⟶ Zb := Jstr.subschemeι
  let W : (Zb).IdealSheafData := (mark i).ker.comap proj
  let base : Jreal.subscheme ⟶ Spec (CommRingCat.of k) :=
    Jreal.subschemeι ≫ pullback.snd uY (p i)
  obtain ⟨r,Hr,hr,_eP,eR,_hCoord,_hP,_H,hR,⟨eTrace⟩⟩ :=
    actual_original_first_prebase_fixed_strict_seam_line
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) D₀ hD₀ s weight hProper i
      (Finset.mem_univ i) (coord i) (hKer i) (hEtale i)
  let _ : IsClosedImmersion (emb i) := by
    let _ : IsClosedImmersion (pullback.fst uY (p i)) :=
      actual_original_first_prebase_exceptional_fibre_closed
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) i
    let _ : IsClosedImmersion m₀ :=
      actual_original_first_prebase_absolute_cut_closed
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns)
    infer_instance
  let _ : IsClosedImmersion r :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) Hr inferInstance
  have hKey : r.ker = W.comap j := by
    calc
      r.ker = ((emb i).ker).comap j :=
        Scheme.IdealSheafData.ker_eq_comap_of_isPullback (emb i) Hr.flip
      _ = W.comap j := congrArg (fun L : (Zb).IdealSheafData => L.comap j)
        (actual_original_first_prebase_exceptional_label_kernel
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i)
  have hGround : eR.hom ≫ Proj.toSpecCoeff (R := k) (attachingGrading k) =
      r ≫ (u ≫ π) := by
    calc
      _ = base := hR
      _ = (base ≫ p i) ≫ π := by rw [Category.assoc,hbase i,Category.comp_id]
      _ = r ≫ (u ≫ π) := by rw [← hr,Category.assoc]
  have hJw : RegularPrincipalAroundEveryPoint Jw :=
    actual_original_first_weighted_vertical_global_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) s weight
  have hD : HasNativeCofinalFrames D := pullback_hasNativeCofinalFrames u D₀ hD₀
  have hM : HasNativeCofinalFrames Mpre :=
    actual_site_tensor_has_native_cofinal_frames D ((Scheme.Modules.pullback j).obj Jw.sheaf)
      hD (pullback_hasNativeCofinalFrames j Jw.sheaf (ideal_hasNativeCofinalFrames Jw hJw))
  have hW : RegularPrincipalAroundEveryPoint W := by
    simpa only [Finset.prod_singleton,pow_one,W] using
      (actual_original_first_weighted_vertical_global_atlas
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) ({i} : Finset ι) (fun _ => 1))
  have hL : Jw' = Jw * W := by
    simpa only [s,Jw,Jw',weight',W,Finset.prod_singleton,Finset.mem_singleton] using
      (actual_native_labelled_weight_increment_product
        (fun b : ι => (mark b).ker.comap proj) weight ({i} : Finset ι)).symm
  obtain ⟨eW₀,_⟩ := actual_original_first_prebase_strict_vertical_ideal_module
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale
    ({i} : Finset ι) (fun _ => 1)
  have eW : (Scheme.Modules.pullback j).obj W.sheaf ≅ (W.comap j).sheaf := by
    simp only [Finset.prod_singleton,pow_one] at eW₀
    exact eW₀
  obtain ⟨eShift⟩ := actual_native_old_weighted_line_shift j D hD Jw W Jw' hJw hW hL eW
  let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := ⟨u ≫ π⟩
  obtain ⟨F,_hF⟩ := actual_native_retained_exceptional_higher_increment k (u ≫ π)
    r (W.comap j) hKey Mpre hM (weight i) d eR hGround eTrace
  exact ⟨(cohomologyBaseLinearEquivOfIso k eShift.symm (d+2)).trans F⟩

end
end BiranII.OriginalFirstPrebaseHigherWeightIncrement
