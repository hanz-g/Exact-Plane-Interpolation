import BiranIIOriginalFirstPrebaseStrictSurfaceOnNativeAxis
import BiranIIOriginalFirstPrebaseExceptionalFibreNativeOpen
import BiranIIOriginalFirstPrebaseNativeExceptionalChart
import BiranIIBinarySpecClosedAxes

/-! On the actual original variable chart the zero fibre is the
scheme-theoretic union of its two actual global components, not merely
of two coordinate proxy divisors. -/
namespace BiranII.OriginalFirstPrebaseZeroFibreAxesUnion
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
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))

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
open BiranII.OriginalFirstStandardReesZeroFibre
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter

open BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.OriginalFirstPrebaseExceptionalFibreNativeOpen
open BiranII.OriginalFirstPrebaseNativeExceptionalChart
open BiranII.OriginalFirstPrebaseActualAxisRegularity
open BiranII.OriginalFirstPrebaseStrictSurfaceOnNativeAxis
open BiranII.BinarySpecClosedAxes

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)
local notation "mark" i:arg => (originalSurfaceZeroRosterMark
  (π := π) (p := p) (hbase := hbase) i)
local notation "imm" K:arg => (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)))

private theorem closed_kernel_comap_of_actual_square
    {A B X Y : Scheme.{u}} (j : A ⟶ X) (ℓ : A ⟶ B) (β : X ⟶ Y) (f : B ⟶ Y)
    [IsClosedImmersion f] (H : IsPullback j ℓ β f) :
    f.ker.comap β = j.ker := by
  have he : H.isoPullback.hom ≫ pullback.fst β f = j := H.isoPullback_hom_fst
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion f β, ← he,
    Scheme.Hom.ker_comp_of_isIso]

private theorem actual_native_mark_cartesian_of_exact_coordinate
    (i : ι) (coord : MvPolynomial (Fin 2) k →ₐ[k] A i) (a : Fin 2)
    (atOrigin : (ρi i) (coord (MvPolynomial.X a)) = 0)
    (b : Polynomial (A i)) (hb : b = Polynomial.C (coord (MvPolynomial.X a)))
    (hx : b ∈ Jb i) :
    let H := Hi i hx
    let c : Polynomial (A i) →+* H := algebraMap (Polynomial (A i)) H
    let B : Ideal H := Ideal.span ({c b} : Set H)
    ∃ κ : k →+* H ⧸ B,
      IsPullback (imm B) (Spec.map (CommRingCat.ofHom κ)) (std i hx ≫ proj) (mark i) := by
  subst b
  exact actual_original_first_prebase_native_exceptional_chart (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i coord a atOrigin

theorem actual_original_first_prebase_zero_fibre_axes_union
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
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    (m₀).ker.comap (std i hX) =
      ((U.ι ≫ m₀).ker).comap (std i hX) ⊓ ((emb i).ker).comap (std i hX) := by
  intro P S F x xS K hx he hX U
  let G := reesAlgebra.grade (Jb i)
  let H := Hi i hX
  let c : S →+* H := algebraMap S H
  let hτ := actual_first_center_chart_tau_mem (π := π) (p := p) (hbase := hbase)
    (i := i) (v := v i) (hv := hv i) (I := I) (hI := hI) (avoid := avoid i) (hp := owns i)
  let s : H := HomogeneousLocalization.Away.mk G
    (reesAlgebra.monomialDegreeOne_mem_grade hX) 1 (reesAlgebra.monomialDegreeOne hτ)
    (by simpa using reesAlgebra.monomialDegreeOne_mem_grade hτ)
  let D : Ideal H := Ideal.span ({c Polynomial.X} : Set H)
  let Aex : Ideal H := Ideal.span ({c xS} : Set H)
  let B : Ideal H := Ideal.span ({s} : Set H)
  let β : Spec (CommRingCat.of H) ⟶ Zb := std i hX
  let eX : pullback uY (p i) ⟶ Zb := emb i
  have hAxes : (RingHom.ker (Ideal.Quotient.mk D)) = Aex ⊓ B :=
    (actual_original_first_prebase_axes_and_cut_intersection (π := π) (p := p)
      (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer hEtale pivot).2.2
  have hD : D = Aex ⊓ B := (Ideal.mk_ker (I := D)).symm.trans hAxes
  obtain ⟨ℓ, Hl, _, _⟩ := actual_original_first_standard_rees_zero_chart_open
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i hX
  have Hl' : IsPullback (imm D) ℓ β m₀ := Hl
  let _ : IsClosedImmersion m₀ := actual_original_first_prebase_absolute_cut_closed (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have h0 : (m₀).ker.comap β = (imm D).ker := closed_kernel_comap_of_actual_square _ _ _ _ Hl'
  have hAt : (ρi i) (coord (MvPolynomial.X pivot)) = 0 := by
    apply (RingHom.mem_ker (f := AlgHom.toRingHom (ρi i))).mp
    rw [hKer]
    exact Ideal.subset_span ⟨pivot, rfl⟩
  have hAxis : xS = Polynomial.C (coord (MvPolynomial.X pivot)) :=
    actual_original_first_prebase_coordinate_axis coord pivot
  obtain ⟨κ, Hκ⟩ := actual_native_mark_cartesian_of_exact_coordinate (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
    i coord pivot hAt xS hAxis hX
  obtain ⟨e, He, _, _⟩ := actual_original_first_prebase_exceptional_fibre_native_open (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
    i hX (imm Aex) (Spec.map (CommRingCat.ofHom κ)) Hκ
  let _ : IsClosedImmersion (pullback.fst uY (p i)) :=
    actual_original_first_prebase_exceptional_fibre_closed (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i
  let _ : IsClosedImmersion eX := by
    change IsClosedImmersion (pullback.fst uY (p i) ≫ m₀)
    infer_instance
  have hE : eX.ker.comap β = (imm Aex).ker :=
    closed_kernel_comap_of_actual_square (imm Aex) e β eX He
  have hS : ((U.ι ≫ m₀).ker).comap β = (imm B).ker :=
    actual_original_first_prebase_strict_surface_on_native_axis (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
      hProper i coord hKer hEtale pivot
  change (m₀).ker.comap β = ((U.ι ≫ m₀).ker).comap β ⊓ eX.ker.comap β
  rw [h0, hS, hE, hD]
  exact (spec_quotient_kernel_inf Aex B).trans (inf_comm _ _)

end
end BiranII.OriginalFirstPrebaseZeroFibreAxesUnion
