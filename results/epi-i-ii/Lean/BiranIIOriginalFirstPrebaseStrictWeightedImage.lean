import BiranIIOriginalFirstPrebaseStrictStructureDirectImage
import BiranIINativeOrdinaryMarkedReesWeightedImage

/-! The exact original first strict surface, over the given original
marked affine charts, has the actual weighted ideal contraction for
any nonnegative weights. This is the same strict Rees blowup atlas
used in the original gluing proof; in particular it applies over
every field of the distinct-point configuration, not only the one
formal degeneration field. -/
namespace BiranII.OriginalFirstPrebaseStrictWeightedImage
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


open BiranII.NativeOrdinaryMarkedReesWeightedImage
open AlgebraicGeometry.Scheme.Modules
open scoped BigOperators

theorem actual_original_first_prebase_strict_weighted_image
    (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    [Fintype ι] (w : ι → ℕ) :
    let u : (Ipre).subscheme ⟶ Y :=
      (Ipre).subschemeι ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    let K : Y.IdealSheafData := ∏ a ∈ (Finset.univ : Finset ι), ((p a).ker)^w a
    let H := K.comap u
    IsProper u ∧ IsIso (nativeStructureDirectImage u) ∧ H.map u = K ∧
      ∃ e : (Scheme.Modules.pushforward u).obj H.sheaf ≅ K.sheaf,
        e.hom ≫ K.sheafι ≫ nativeStructureDirectImage u =
          (Scheme.Modules.pushforward u).map H.sheafι := by
  classical
  intro u K H
  let R (i : ι) : CommAlgCat.{u} k := CommAlgCat.of k (A i)
  let J (i : ι) : Ideal (R i) := RingHom.ker (AlgHom.toRingHom (ρi i))
  let W : Y.Opens := sY ⁻¹ᵁ Wb
  obtain ⟨off,HO,_hOff,_hRange⟩ := actual_original_first_prebase_strict_native_off_chart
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
  obtain ⟨_hIdeal,_hW,hCov,_hSep⟩ := actual_original_first_strict_marked_centre_cover
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  let _ : ∀ i, IsClosedImmersion (p i) := fun i =>
    isClosedImmersion_of_comp_eq_id π (p i) (hbase i)
  have hMark (i : ι) : Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (ρi i))) ≫ v i = p i :=
    original_surface_affine_point_reads_label (v := v i) (p := p i) (π := π)
      (hp := owns i) (hv := hv i) (hpk := hbase i)
  have hW : (W : Set ↥Y) = (⋃ a, Set.range (p a))ᶜ :=
    actual_original_first_prebase_zero_preimage_off_support π p hbase I hI
  have hAvoidW (i : ι) : Disjoint (Set.range W.ι) (Set.range (p i)) := by
    apply Set.disjoint_left.mpr
    intro x hx hxi
    obtain ⟨z,rfl⟩ := hx
    have hz : W.ι z ∈ (W : Set ↥Y) := z.property
    rw [hW] at hz
    exact hz (Set.mem_iUnion.mpr ⟨i,hxi⟩)
  exact actual_native_ordinary_marked_rees_weighted_image u p R v (fun i => ρi i)
    hMark avoid coord hKer hEtale W off HO hAvoidW l hCart hCov w
end
end BiranII.OriginalFirstPrebaseStrictWeightedImage
