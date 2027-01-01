import BiranIIOriginalFirstPrebaseStrictVerticalIdeal
import BiranIIOriginalFirstPrebaseStrictStructureDirectImage
import BiranIINativeWeightedPullbackFiniteSections
/-! The genuine original S0 marked chart is open Cartesian over the
same original surface affine map v_i, with Bl_(ker ρ_i)(Spec A_i)
as the actual native Rees chart. This is not another base or mark. -/
namespace BiranII.OriginalFirstPrebaseStrictWeightedFinite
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



open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian




open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstPrebaseCutOffMarksOpen
open BiranII.OriginalFirstPrebaseActualOffPivotImage
open BiranII.OriginalFirstStandardReesZeroFibre
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter

open BiranII.OriginalFirstPrebaseStrictSurfaceOnNativeAxis
open BiranII.OriginalFirstPrebaseStrictSurfaceOnTau
open BiranII.OriginalFirstPrebaseThreeChartCover
open BiranII.FirstStrictNativeReesRetraction BiranII.FirstStrictNativeReesMarkedPiece
open BiranII.FirstStrictNativeReesProjInclusion HomogeneousLocalization

local notation "Ipre" => (originalFirstPrebaseStrictSurfaceImageIdeal
  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseStrictMarkedPiece BiranII.FirstStrictNativeReesProjection
open BiranII.OriginalFirstCenterRelativeBase BiranII.OriginalFirstCenterRelativeSourceDiagram

open BiranII.OriginalFirstPrebaseStrictNativeChart BiranII.OriginalFirstPrebaseStrictNativeOffChart
open BiranII.OriginalFirstStrictMarkedCentreCover BiranII.OriginalMarkedCoordinateRegularPair
open BiranII.SelectedNativeVerticalIntegralCover TopologicalSpace
open scoped nonZeroDivisors

open AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalFirstPrebaseStrictIntegral BiranII.NativeIntegralRegularIdealPullback
open BiranII.OriginalFirstWeightedVerticalGlobalAtlas
open EPI.ActualNativeRegularIdealPullback
open scoped BigOperators

open BiranII.OriginalFirstPrebaseStrictVerticalIdeal
open BiranII.OriginalFirstPrebaseStrictStructureDirectImage BiranII.NativeWeightedPullbackFiniteSections
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection

/-! On the genuine original first strict surface, the actual
weighted old line has finite Γ as soon as the same original base line
has finite Γ. We use the proven native structure direct image and the
same actual vertical module image. This needs no proper-cohomology
import, and does not claim arbitrary-base Γ finite without its input. -/
theorem actual_original_first_prebase_strict_weighted_sections_finite
    [IsIntegral Y] (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    (sV : Finset ι) (weightV : ι → ℕ)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    let j : (Ipre).subscheme ⟶ Zb := (Ipre).subschemeι
    let u : (Ipre).subscheme ⟶ Y := j ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    let JV : (Zb).IdealSheafData := ∏ i ∈ sV,
      (((originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker).comap proj) ^ weightV i
    let Mpre : (Ipre).subscheme.Modules := siteTensor ((Scheme.Modules.pullback u).obj D₀) ((Scheme.Modules.pullback j).obj JV.sheaf)
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : (Ipre).subscheme.Over (Spec (CommRingCat.of k)) := ⟨u ≫ π⟩
    Module.Finite k Γ(D₀,⊤) → Module.Finite k Γ(Mpre,⊤) := by
  intro j u JV Mpre overY overS hFinite
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : (Ipre).subscheme.Over (Spec (CommRingCat.of k)) := overS
  let _ : u.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  have hη := actual_original_first_prebase_strict_structure_direct_image
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale
  obtain ⟨eJ,_hJ⟩ := actual_original_first_prebase_strict_vertical_ideal_module
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale sV weightV
  let A₀ := (Scheme.Modules.pullback u).obj D₀
  let eL : Mpre ≅ siteTensor A₀ (JV.comap j).sheaf :=
    TauCeti.SheafOfModules.tensorProductCongrRight (Ipre).subscheme.sheaf (M := A₀) eJ
  exact actual_native_weighted_pullback_global_sections_finite k u D₀ hD₀ hη (JV.comap j) Mpre eL hFinite

end
end BiranII.OriginalFirstPrebaseStrictWeightedFinite
