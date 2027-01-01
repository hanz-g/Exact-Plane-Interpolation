import BiranIIOriginalFirstPrebaseNativeOffMarksOpen

namespace BiranII.OriginalFirstPrebaseCutOffMarksOpen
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


open BiranII.OriginalFirstPrebaseNativeOffMarksOpen
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



theorem actual_original_first_prebase_cut_off_marks_open
    (i : ι) (coord : MvPolynomial (Fin 2) k →ₐ[k] A i) (a : Fin 2)
    (atOrigin : (ρi i) (coord (MvPolynomial.X a)) = 0) :
    let x : Polynomial (A i) := Polynomial.C (coord (MvPolynomial.X a))
    let hx : x ∈ Jb i := actual_first_prebase_selected_axis_mem_center
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord a atOrigin
    let H := Hi i hx
    let c : Polynomial (A i) →+* H := algebraMap (Polynomial (A i)) H
    let D : Ideal H := Ideal.span ({c Polynomial.X} : Set H)
    let q : H →+* H ⧸ D := Ideal.Quotient.mk D
    ∀ ℓ : Spec (CommRingCat.of (H ⧸ D)) ⟶ pullback Pu z₀,
      IsPullback (Spec.map (CommRingCat.ofHom q)) ℓ (std i hx) m₀ →
      ℓ ⁻¹ᵁ (uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)) = PrimeSpectrum.basicOpen (q (c x)) := by
  intro x hx H c D q ℓ Hl
  let rY := pullback.fst π (originalParameterProjection k)
  let w := (std i hx ≫ proj) ≫ rY
  let j : Spec (CommRingCat.of (H ⧸ D)) ⟶ Spec (CommRingCat.of H) :=
    Spec.map (CommRingCat.ofHom q)
  let U : Y.Opens := sY ⁻¹ᵁ Wb
  have hL : ℓ ≫ m₀ = j ≫ std i hx := Hl.w.symm
  have hu : uY = (m₀ ≫ proj) ≫ rY :=
    actual_original_first_prebase_absolute_zero_to_surface_readback
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have hComp : ℓ ≫ uY = j ≫ w := by
    calc
      ℓ ≫ uY = ℓ ≫ ((m₀ ≫ proj) ≫ rY) := congrArg (ℓ ≫ ·) hu
      _ = (ℓ ≫ m₀) ≫ (proj ≫ rY) :=
        (congrArg (ℓ ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
      _ = (j ≫ std i hx) ≫ (proj ≫ rY) := congrArg (· ≫ (proj ≫ rY)) hL
      _ = j ≫ w :=
        (Category.assoc _ _ _).trans (congrArg (j ≫ ·) (Category.assoc _ _ _).symm)
  have hw : w ⁻¹ᵁ U = PrimeSpectrum.basicOpen (c x) :=
    actual_original_first_native_off_marks_open
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i coord a atOrigin
  change ℓ ⁻¹ᵁ (uY ⁻¹ᵁ U) = _
  rw [← Scheme.Hom.comp_preimage, hComp, Scheme.Hom.comp_preimage, hw]
  exact SpecMap_preimage_basicOpen (CommRingCat.ofHom q) (c x)

theorem actual_original_first_prebase_cut_off_marks_open_of_coordinate
    (i : ι) (coord : MvPolynomial (Fin 2) k →ₐ[k] A i) (a : Fin 2)
    (atOrigin : (ρi i) (coord (MvPolynomial.X a)) = 0)
    (b : Polynomial (A i)) (hb : b = Polynomial.C (coord (MvPolynomial.X a)))
    (hx : b ∈ Jb i) :
    let H := Hi i hx
    let c : Polynomial (A i) →+* H := algebraMap (Polynomial (A i)) H
    let D : Ideal H := Ideal.span ({c Polynomial.X} : Set H)
    let q : H →+* H ⧸ D := Ideal.Quotient.mk D
    ∀ ℓ : Spec (CommRingCat.of (H ⧸ D)) ⟶ pullback Pu z₀,
      IsPullback (Spec.map (CommRingCat.ofHom q)) ℓ (std i hx) m₀ →
      ℓ ⁻¹ᵁ (uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)) = PrimeSpectrum.basicOpen (q (c b)) := by
  subst b
  exact actual_original_first_prebase_cut_off_marks_open
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i coord a atOrigin

end
end BiranII.OriginalFirstPrebaseCutOffMarksOpen
