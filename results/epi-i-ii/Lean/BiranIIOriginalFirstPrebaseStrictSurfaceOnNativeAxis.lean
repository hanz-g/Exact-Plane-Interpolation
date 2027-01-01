import BiranIIOriginalFirstPrebaseStrictSurfaceImage
import BiranIIOriginalFirstPrebaseCutOffMarksOpen
import BiranIIOriginalFirstPrebaseActualOffPivotImage
import BiranIIOriginalFirstStandardReesZeroFibre
import BiranIIReesCutRestrictedImage

/-! On the two actual variable charts, the global schematic closure of
the original off-mark surface is the local opposing ratio axis, not
just an affine computation of a different closure. -/
namespace BiranII.OriginalFirstPrebaseStrictSurfaceOnNativeAxis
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
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)


open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstPrebaseCutOffMarksOpen
open BiranII.OriginalFirstPrebaseActualOffPivotImage
open BiranII.OriginalFirstStandardReesZeroFibre
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter

theorem actual_original_first_prebase_strict_surface_on_native_axis
    (hProper : IsProper Pu) (i : ι)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) (pivot : Fin 2) :
    let P := MvPolynomial (Option (Fin 2)) k
    let S := Polynomial (A i)
    let F : P →+* S := originalFirstPrebaseCoordinateCoeff coord
    let x : P := MvPolynomial.X (some pivot)
    let xS : S := F x
    let K : Ideal P := Ideal.span (MvPolynomial.X '' (Set.univ : Set (Option (Fin 2))))
    let hx : x ∈ K := Ideal.subset_span ⟨some pivot, Set.mem_univ _, rfl⟩
    let he : K.map F = Jb i := actual_original_first_prebase_local_center_is_coordinate_extension
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
    let hX : xS ∈ Jb i := he ▸ Ideal.mem_map_of_mem F hx
    let G := reesAlgebra.grade (Jb i)
    let H := HomogeneousLocalization.Away G (reesAlgebra.monomialDegreeOne hX)
    let _c : S →+* H := algebraMap S H
    let hτ := actual_first_center_chart_tau_mem (v := v i) (π := π) (hv := hv i) (p := p)
      (hbase := hbase) (i := i) (I := I) (avoid := avoid i) (hI := hI) (hp := owns i)
    let s : H := HomogeneousLocalization.Away.mk G
      (reesAlgebra.monomialDegreeOne_mem_grade hX) 1 (reesAlgebra.monomialDegreeOne hτ)
      (by simpa using reesAlgebra.monomialDegreeOne_mem_grade hτ)
    let B : Ideal H := Ideal.span ({s} : Set H)
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    ((U.ι ≫ m₀).ker).comap (std i hX) =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk B))).ker := by
  intro P S F x xS K hx he hX G H c hτ s B U
  let D : Ideal H := Ideal.span ({c Polynomial.X} : Set H)
  let q : H →+* H ⧸ D := Ideal.Quotient.mk D
  let L := Localization.Away (q (c xS))
  let j : Spec (CommRingCat.of (H ⧸ D)) ⟶ Spec (CommRingCat.of H) :=
    Spec.map (CommRingCat.ofHom q)
  let r : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (H ⧸ D)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (H ⧸ D) L))
  let β : Spec (CommRingCat.of H) ⟶ Zb := std i hX
  obtain ⟨ℓ, Hl, _, _⟩ := actual_original_first_standard_rees_zero_chart_open
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i hX
  have hCut : IsPullback j ℓ β m₀ := Hl
  have hAt : (ρi i) (coord (MvPolynomial.X pivot)) = 0 := by
    apply (RingHom.mem_ker (f := AlgHom.toRingHom (ρi i))).mp
    rw [hKer]
    exact Ideal.subset_span ⟨pivot, rfl⟩
  have hAxis : xS = Polynomial.C (coord (MvPolynomial.X pivot)) :=
    actual_original_first_prebase_coordinate_axis coord pivot
  have hPre : ℓ ⁻¹ᵁ U = PrimeSpectrum.basicOpen (q (c xS)) :=
    actual_original_first_prebase_cut_off_marks_open_of_coordinate
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i coord pivot hAt xS hAxis hX ℓ hCut
  have hImg : IsOpenImmersion r ∧ r.opensRange = PrimeSpectrum.basicOpen (q (c xS)) ∧
      RingHom.ker ((algebraMap (H ⧸ D) L).comp q) = B ∧
      (r ≫ j).ker = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk B))).ker :=
    actual_original_first_prebase_off_pivot_scheme_image
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer hEtale pivot
  let _ : IsOpenImmersion β := actual_original_first_glued_standard_rees_open
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i hX
  let _ : IsOpenImmersion r := hImg.1
  let _ : QuasiCompact (U.ι ≫ m₀) :=
    actual_original_first_prebase_strict_surface_image_quasiCompact
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper
  have hRes : ((U.ι ≫ m₀).ker).comap β = (r ≫ j).ker :=
    BiranII.ReesCutRestrictedImage.cut_image_comap_eq_of_same_open_range
      j ℓ β m₀ U r hCut (hImg.2.1.trans hPre.symm)
  exact hRes.trans hImg.2.2.2

end
end BiranII.OriginalFirstPrebaseStrictSurfaceOnNativeAxis
