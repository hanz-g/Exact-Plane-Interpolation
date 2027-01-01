import BiranIIOriginalFirstPrebaseStrictVerticalIdeal
import BiranIINativeOldWeightedLineShift
import BiranIINativeIsoGroundGlobalSections

/-! The literal old attaching curves on the original first strict
component are exactly the closed ideals obtained by restricting the
original weighted-vertical label ideals. No different surface,
coordinate trivialization or marked roster is inserted. -/
namespace BiranII.OriginalFirstPrebaseShiftedLineSections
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



open BiranII
open BiranII.OriginalFirstPrebaseStrictVerticalIdeal
open BiranII.OriginalFirstWeightedVerticalGlobalAtlas
open BiranII.NativeOldWeightedLineShift BiranII.NativeIsoGroundGlobalSections
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open EPI.ActualNativeFrameTransport
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.OriginalSurfaceAffineLabel
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff (v := v i) (p := p i)
  (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

theorem actual_original_first_prebase_shifted_line_sections
    [Fintype ι] [DecidableEq ι] [IsIntegral Y] (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) (weight : ι → ℕ) (T : Finset ι) :
    let s : Finset ι := Finset.univ
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let Jstr : (Zb).IdealSheafData := (U.ι ≫ m₀).ker
    let j := Jstr.subschemeι
    let J (i : ι) := (mark i).ker.comap proj
    let H : (Zb).IdealSheafData := ∏ i ∈ s, J i ^ weight i
    let L : (Zb).IdealSheafData := ∏ i ∈ s, J i ^ (weight i + if i ∈ T then 1 else 0)
    let toY : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
    let u := j ≫ toY
    let D : Jstr.subscheme.Modules := (Scheme.Modules.pullback u).obj D₀
    let M : Jstr.subscheme.Modules := siteTensor D ((Scheme.Modules.pullback j).obj H.sheaf)
    let M' : Jstr.subscheme.Modules := siteTensor D ((Scheme.Modules.pullback j).obj L.sheaf)
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := ⟨u ≫ π⟩
    Nonempty (siteTensor M (∏ i ∈ T, (J i).comap j).sheaf ≅ M') ∧
      Module.finrank k Γ(siteTensor M (∏ i ∈ T, (J i).comap j).sheaf,⊤) =
        Module.finrank k Γ(M',⊤) := by
  classical
  intro s U Jstr j J H L toY u D M M' overY overJ
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := overJ
  let W : (Zb).IdealSheafData := ∏ i ∈ T, J i ^ (1 : ℕ)
  obtain ⟨eW,_heW⟩ := actual_original_first_prebase_strict_vertical_ideal_module
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale T (fun _ => 1)
  have hH := actual_original_first_weighted_vertical_global_atlas
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) s weight
  have hW := actual_original_first_weighted_vertical_global_atlas
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) T (fun _ => 1)
  have hL : L = H * W := by
    change (∏ i ∈ Finset.univ, J i ^ (weight i + if i ∈ T then 1 else 0)) =
      (∏ i ∈ Finset.univ, J i ^ weight i) * (∏ i ∈ T, J i ^ (1 : ℕ))
    simp only [pow_one]
    exact (actual_native_labelled_weight_increment_product J weight T).symm
  have hC : W.comap j = ∏ i ∈ T, (J i).comap j := by
    simp only [W,Scheme.IdealSheafData.comap_prod,pow_one]
  obtain ⟨eShift⟩ := actual_native_old_weighted_line_shift j D
    (pullback_hasNativeCofinalFrames u D₀ hD₀) H W L hH hW hL eW
  let eC : (∏ i ∈ T, (J i).comap j).sheaf ≅ (W.comap j).sheaf :=
    eqToIso (congrArg (fun I : Jstr.subscheme.IdealSheafData => I.sheaf) hC.symm)
  let E : siteTensor M (∏ i ∈ T, (J i).comap j).sheaf ≅ M' :=
    (TauCeti.SheafOfModules.tensorProductCongrRight Jstr.subscheme.sheaf (M := M) eC) ≪≫ eShift
  exact ⟨⟨E⟩,(nativeActualModuleIsoGroundSections k E).finrank_eq⟩

end
end BiranII.OriginalFirstPrebaseShiftedLineSections
