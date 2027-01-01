import BiranIIOriginalFirstPrebaseStrictNativeChart
import BiranIIOriginalFirstPrebaseStrictNativeOffChart
import BiranIIOriginalFirstStrictMarkedCentreCover
import BiranIIOriginalMarkedCoordinateRegularPair
import BiranIINativeSelectedVerticalStructure


/-! The genuine original S0 marked chart is open Cartesian over the
same original surface affine map v_i, with Bl_(ker ρ_i)(Spec A_i)
as the actual native Rees chart. This is not another base or mark. -/
namespace BiranII.OriginalFirstPrebaseStrictStructureDirectImage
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

local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)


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

/-! Actual original S0 over Y, using exact marked native Rees charts
and true off-center identity. A structure direct-image isomorphism,
not inferred from properness or assumed normality. -/
theorem actual_original_first_prebase_strict_structure_direct_image
    (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i))))) :
    let u : (Ipre).subscheme ⟶ Y :=
      (Ipre).subschemeι ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    IsIso (nativeStructureDirectImage u) := by
  classical
  intro u
  let R : ι → CommRingCat.{u} := fun i => CommRingCat.of (A i)
  let J : ∀ i, Ideal (R i) := fun i => RingHom.ker (AlgHom.toRingHom (ρi i))
  let x : ∀ i, R i := fun i => coord i (MvPolynomial.X (0 : Fin 2))
  let y : ∀ i, R i := fun i => coord i (MvPolynomial.X (1 : Fin 2))
  have hReg (i : ι) := actual_original_marked_coordinate_regular_pair (coord i) (ρi i) (hKer i) (hEtale i)
  let W : Y.Opens := sY ⁻¹ᵁ Wb
  obtain ⟨off,HO,_hOff,_hRange⟩ :=
    actual_original_first_prebase_strict_native_off_chart
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
  have hChart (i : ι) : ∃ l : Proj (grade (J i)) ⟶ (Ipre).subscheme,
      IsPullback (Proj.toSpecCoeff (R := R i) (grade (J i))) l (v i) u ∧
      IsOpenImmersion l :=
    actual_original_first_prebase_strict_native_chart
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper i (coord i) (hKer i) (hEtale i)
  choose l hCart hOpen using hChart
  let _ : ∀ i, IsOpenImmersion (l i) := hOpen
  obtain ⟨_hIdeal,_hW,hCov,_hSep⟩ :=
    actual_original_first_strict_marked_centre_cover
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
  exact actual_native_selected_vertical_structure u W off HO R J x y
    (fun i => (hReg i).1) (fun i => (hReg i).2.1)
    (fun i => (hReg i).2.2.1) (fun i => (hReg i).2.2.2.1)
    (fun i => (hReg i).2.2.2.2.1) (fun i => (hReg i).2.2.2.2.2)
    v l hCart hCov

end
end BiranII.OriginalFirstPrebaseStrictStructureDirectImage
