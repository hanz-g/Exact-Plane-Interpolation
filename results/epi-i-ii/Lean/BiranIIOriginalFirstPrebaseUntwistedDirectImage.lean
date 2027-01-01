import BiranIIOriginalFirstPrebaseStrictStructureDirectImage
import BiranIINativeWeightedLineDirectImage

/-! The literal zero-weight pulled original old line has the actual
direct image D₀ under the SAME original first strict blow-down.
Uses the previously checked native structure direct image and the
actual framed projection formula. No acyclicity or base H² claim. -/
namespace BiranII.OriginalFirstPrebaseUntwistedDirectImage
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
open BiranII.NativeSelectedVerticalStructure BiranII.NativeIdealDirectImage
open scoped nonZeroDivisors

open BiranII.OriginalFirstPrebaseStrictStructureDirectImage
open BiranII.NativeProjectionFormulaArrow BiranII.NativeProjectionFormulaFramed
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection

theorem actual_original_first_prebase_untwisted_direct_image
    (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    let u : (Ipre).subscheme ⟶ Y :=
      (Ipre).subschemeι ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    Nonempty ((Scheme.Modules.pushforward u).obj ((Scheme.Modules.pullback u).obj D₀) ≅ D₀) := by
  intro u
  have hη : IsIso (nativeStructureDirectImage u) :=
    actual_original_first_prebase_strict_structure_direct_image
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p)
      (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      hProper coord hKer hEtale
  let OY := SheafOfModules.unit Y.ringCatSheaf
  let OX := SheafOfModules.unit (Ipre).subscheme.ringCatSheaf
  let eη : OY ≅ (Scheme.Modules.pushforward u).obj OX :=
    @asIso _ _ _ _ (nativeStructureDirectImage u) hη
  let D := (Scheme.Modules.pullback u).obj D₀
  let φ := nativeProjectionFormulaArrow u D₀ OX
  let _ : IsIso φ := actual_native_projection_formula_isIso u D₀ OX hD₀
  let e : D₀ ≅ (Scheme.Modules.pushforward u).obj D :=
    (TauCeti.SheafOfModules.tensorProductUnitIsoRight Y.sheaf D₀).symm ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight Y.sheaf (M := D₀) eη ≪≫
      asIso φ ≪≫ (Scheme.Modules.pushforward u).mapIso
        (TauCeti.SheafOfModules.tensorProductUnitIsoRight (Ipre).subscheme.sheaf D)
  exact ⟨e.symm⟩

end
end BiranII.OriginalFirstPrebaseUntwistedDirectImage
