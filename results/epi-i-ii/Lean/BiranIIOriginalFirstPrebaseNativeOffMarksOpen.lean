import BiranIIOriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
import BiranIIOriginalFirstPrebaseAxesExceptionalIdeal
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! The inverse image of the complement of the original marks in the
actual original native variable chart is exactly the literal pivot
basic open. This is proven before any closed parameter or global
strict-transform identification. -/
namespace BiranII.OriginalFirstPrebaseNativeOffMarksOpen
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
local notation "jb" i:arg => (originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))

local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)


open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


theorem actual_original_first_native_surface_mark_kernel_is_pivot
    (i : ι) (coord : MvPolynomial (Fin 2) k →ₐ[k] A i) (a : Fin 2)
    (atOrigin : (ρi i) (coord (MvPolynomial.X a)) = 0) :
    let x : Polynomial (A i) := Polynomial.C (coord (MvPolynomial.X a))
    let hx : x ∈ Jb i := actual_first_prebase_selected_axis_mem_center
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord a atOrigin
    let H := Hi i hx
    let c : Polynomial (A i) →+* H := algebraMap (Polynomial (A i)) H
    (RingHom.ker (AlgHom.toRingHom (ρi i))).map
       (c.comp (Polynomial.C : A i →+* Polynomial (A i))) = Ideal.span ({c x} : Set H) := by
  intro x hx H c
  let r : A i →+* k := AlgHom.toRingHom (ρi i)
  let f : A i →+* H := c.comp Polynomial.C
  have hJ : (RingHom.ker r).map Polynomial.C ≤
      RingHom.ker (Polynomial.eval₂RingHom r (0 : k)) := by
    rw [actual_absolute_affine_tau_center r]
    exact le_sup_left
  have hExt : (RingHom.ker (Polynomial.eval₂RingHom r (0 : k))).map c =
      Ideal.span ({c x} : Set H) :=
    actual_first_prebase_axis_exceptional_is_original_mark_kernel
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord a atOrigin
  change (RingHom.ker r).map f = Ideal.span ({c x} : Set H)
  apply le_antisymm
  · rw [← hExt]
    change (RingHom.ker r).map (c.comp Polynomial.C) ≤ _
    rw [← Ideal.map_map]
    exact Ideal.map_mono hJ
  · apply Ideal.span_le.mpr
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact Ideal.mem_map_of_mem f (RingHom.mem_ker.mpr atOrigin)

theorem actual_original_first_native_off_marks_open
    (i : ι) (coord : MvPolynomial (Fin 2) k →ₐ[k] A i) (a : Fin 2)
    (atOrigin : (ρi i) (coord (MvPolynomial.X a)) = 0) :
    let x : Polynomial (A i) := Polynomial.C (coord (MvPolynomial.X a))
    let hx : x ∈ Jb i := actual_first_prebase_selected_axis_mem_center
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord a atOrigin
    let H := Hi i hx
    let c : Polynomial (A i) →+* H := algebraMap (Polynomial (A i)) H
    (((std i hx ≫ proj) ≫ pullback.fst π (originalParameterProjection k)) ⁻¹ᵁ
      (sY ⁻¹ᵁ Wb)) = PrimeSpectrum.basicOpen (c x) := by
  intro x hx H c
  let f : A i →+* H := c.comp Polynomial.C
  let ψ : Spec (CommRingCat.of H) ⟶ Spec (CommRingCat.of (A i)) :=
    Spec.map (CommRingCat.ofHom f)
  let r : A i →+* k := AlgHom.toRingHom (ρi i)
  let μ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (A i)) :=
    Spec.map (CommRingCat.ofHom r)
  let C : A i →+* Polynomial (A i) := Polynomial.C
  let g : Spec (CommRingCat.of H) ⟶ Spec (CommRingCat.of (Polynomial (A i))) :=
    Spec.map (CommRingCat.ofHom c)
  let rY := pullback.fst π (originalParameterProjection k)
  let U : Y.Opens := sY ⁻¹ᵁ Wb
  have hU : (U : Set ↥Y) = (⋃ i, Set.range (p i))ᶜ :=
    actual_original_first_prebase_zero_preimage_off_support π p hbase I hI
  have hK : (RingHom.ker r).map f = Ideal.span ({c x} : Set H) :=
    actual_original_first_native_surface_mark_kernel_is_pivot
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i coord a atOrigin
  have hr : Function.Surjective r := by
    intro b
    exact ⟨algebraMap k (A i) b, AlgHom.commutes (ρi i) b⟩
  have hPrimeRange (a : PrimeSpectrum (A i)) :
      a ∈ Set.range (PrimeSpectrum.comap r) ↔ RingHom.ker r ≤ a.asIdeal := by
    constructor
    · rintro ⟨b, rfl⟩ y hy
      change r y ∈ b.asIdeal
      rw [RingHom.mem_ker.mp hy]
      exact b.asIdeal.zero_mem
    · intro ha
      let _ : a.asIdeal.IsPrime := a.isPrime
      let b : PrimeSpectrum k := ⟨a.asIdeal.map r, Ideal.map_isPrime_of_surjective hr ha⟩
      refine ⟨b, PrimeSpectrum.ext ?_⟩
      change (a.asIdeal.map r).comap r = a.asIdeal
      rw [Ideal.comap_map_of_surjective r hr]
      exact sup_eq_left.mpr ha
  have hR (z : Spec (CommRingCat.of H)) : ψ z ∈ Set.range μ ↔ c x ∈ z.asIdeal := by
    change PrimeSpectrum.comap f z ∈ Set.range (PrimeSpectrum.comap r) ↔ c x ∈ z.asIdeal
    rw [hPrimeRange (PrimeSpectrum.comap f z)]
    change RingHom.ker r ≤ z.asIdeal.comap f ↔ _
    rw [← Ideal.map_le_iff_le_comap, hK]
    constructor
    · exact fun h => h (Ideal.mem_span_singleton_self (c x))
    · intro h
      apply Ideal.span_le.mpr
      intro b hb
      obtain rfl := Set.mem_singleton_iff.mp hb
      exact h
  have hLabel : μ ≫ v i = p i :=
    original_surface_affine_point_reads_label
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)
  have hMark (t : Spec (CommRingCat.of k)) : v i (μ t) = p i t :=
    (Scheme.Hom.comp_apply μ (v i) t).symm.trans
      (congrArg (fun f' : Spec (CommRingCat.of k) ⟶ Y => f' t) hLabel)
  have hAll (y : Spec (CommRingCat.of (A i))) :
      v i y ∈ (⋃ j, Set.range (p j)) ↔ y ∈ Set.range μ := by
    constructor
    · intro hy
      obtain ⟨j, t, hj⟩ := Set.mem_iUnion.mp hy
      have hji : j = i := by
        by_contra hn
        exact Set.disjoint_left.mp (avoid i j hn) ⟨y, rfl⟩ ⟨t, hj⟩
      subst j
      exact ⟨t, (v i).injective ((hMark t).trans hj)⟩
    · intro hy
      obtain ⟨t, rfl⟩ := hy
      exact Set.mem_iUnion.mpr ⟨i, t, (hMark t).symm⟩
  have hc : (std i hx) ≫ proj = g ≫ jb i :=
    actual_original_first_glued_standard_rees_over_product
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i hx
  have hJ : jb i ≫ rY = Spec.map (CommRingCat.ofHom C) ≫ v i :=
    pullback.lift_fst _ _ _
  have hψ : g ≫ Spec.map (CommRingCat.ofHom C) = ψ := by
    change Spec.map (CommRingCat.ofHom c) ≫ Spec.map (CommRingCat.ofHom C) =
      Spec.map (CommRingCat.ofHom f)
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, f, C]
  have hNative : ((std i hx ≫ proj) ≫ rY) = ψ ≫ v i := by
    rw [hc, Category.assoc, hJ, ← Category.assoc, hψ]
  change (((std i hx ≫ proj) ≫ rY) ⁻¹ᵁ U) = PrimeSpectrum.basicOpen (c x)
  rw [hNative]
  ext z
  change (ψ ≫ v i) z ∈ (U : Set ↥Y) ↔ z ∈ PrimeSpectrum.basicOpen (c x)
  rw [Scheme.Hom.comp_apply, hU]
  exact not_congr ((hAll (ψ z)).trans (hR z))

end
end BiranII.OriginalFirstPrebaseNativeOffMarksOpen
