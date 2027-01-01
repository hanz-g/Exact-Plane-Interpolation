import BiranIIOriginalFirstPrebaseNativeTauExceptionalChart
import BiranIIOriginalFirstPrebaseStrictSurfaceImage
import BiranIIOriginalFirstStandardReesZeroFibre
import BiranIIReesCutRestrictedImage

/-! The actual global strict surface misses the τ-arm of the original
label, since that entire zero chart projects to the same original mark. -/
namespace BiranII.OriginalFirstPrebaseStrictSurfaceOnTau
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

local notation "Xb" => (pullback π (originalParameterProjection k))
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



open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstStandardReesZeroFibre

open BiranII.OriginalFirstPrebaseNativeTauExceptionalChart
open BiranII.ReesCutRestrictedImage

local notation "mark" i:arg => (originalSurfaceZeroRosterMark
  (π := π) (p := p) (hbase := hbase) i)

theorem actual_original_first_prebase_strict_surface_ideal_is_unit_on_tau
    (hProper : IsProper Pu) (i : ι) :
    let hx := actual_first_center_chart_tau_mem (π := π) (p := p) (hbase := hbase)
      (i := i) (v := v i) (hv := hv i) (I := I) (hI := hI) (avoid := avoid i) (hp := owns i)
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    ((U.ι ≫ m₀).ker).comap (std i hx) = ⊤ := by
  intro hx U
  let H := Hi i hx
  let c : Polynomial (A i) →+* H := algebraMap (Polynomial (A i)) H
  let D : Ideal H := Ideal.span ({c Polynomial.X} : Set H)
  let q : H →+* H ⧸ D := Ideal.Quotient.mk D
  let j : Spec (CommRingCat.of (H ⧸ D)) ⟶ Spec (CommRingCat.of H) :=
    Spec.map (CommRingCat.ofHom q)
  let β : Spec (CommRingCat.of H) ⟶ Zb := std i hx
  let rY : Xb ⟶ Y := pullback.fst π (originalParameterProjection k)
  obtain ⟨ℓ, Hℓ, _, _⟩ := actual_original_first_standard_rees_zero_chart_open
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i hx
  obtain ⟨κ, Hκ⟩ := actual_original_first_prebase_native_tau_exceptional_chart
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i
  let b : Spec (CommRingCat.of (H ⧸ D)) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom κ)
  have hMark : j ≫ (β ≫ proj) = b ≫ (mark i) := Hκ.w
  have Hcut : IsPullback j ℓ β m₀ := Hℓ
  have hLeg : ℓ ≫ m₀ = j ≫ β := Hcut.w.symm
  have hY : uY = (m₀ ≫ proj) ≫ rY :=
    actual_original_first_prebase_absolute_zero_to_surface_readback (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have hm : (mark i) ≫ rY = p i := pullback.lift_fst _ _ _
  have hLb : ℓ ≫ uY = b ≫ p i := by
    calc
      ℓ ≫ uY = ((ℓ ≫ m₀) ≫ proj) ≫ rY := by simp only [hY, Category.assoc]
      _ = ((j ≫ β) ≫ proj) ≫ rY := congrArg (fun h => (h ≫ proj) ≫ rY) hLeg
      _ = (j ≫ (β ≫ proj)) ≫ rY := congrArg (· ≫ rY) (Category.assoc _ _ _)
      _ = (b ≫ (mark i)) ≫ rY := congrArg (· ≫ rY) hMark
      _ = b ≫ p i := (Category.assoc _ _ _).trans (congrArg (b ≫ ·) hm)
  let V : (Spec (CommRingCat.of (H ⧸ D))).Opens := ℓ ⁻¹ᵁ U
  have hU : ((sY ⁻¹ᵁ Wb) : Set ↥Y) = (⋃ i, Set.range (p i))ᶜ :=
    actual_original_first_prebase_zero_preimage_off_support π p hbase I hI
  have hEmpty : V = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro y hy
    change uY (ℓ y) ∈ ((sY ⁻¹ᵁ Wb) : Set ↥Y) at hy
    rw [hU] at hy
    have hEq : uY (ℓ y) = p i (b y) :=
      (Scheme.Hom.comp_apply ℓ uY y).symm.trans
        ((congrArg (fun (h : Spec (CommRingCat.of (H ⧸ D)) ⟶ Y) => h y) hLb).trans
          (Scheme.Hom.comp_apply b (p i) y))
    exact (hy (Set.mem_iUnion.mpr ⟨i, b y, hEq.symm⟩)).elim
  let _ : IsEmpty ↥(V.toScheme) := ⟨fun z => hEmpty.le z.property⟩
  let _ : IsOpenImmersion β := actual_original_first_glued_standard_rees_open (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i hx
  let _ : QuasiCompact (U.ι ≫ m₀) :=
    actual_original_first_prebase_strict_surface_image_quasiCompact (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper
  have hR : V.ι.opensRange = ℓ ⁻¹ᵁ U := V.opensRange_ι
  have hRestr : ((U.ι ≫ m₀).ker).comap β = (V.ι ≫ j).ker :=
    cut_image_comap_eq_of_same_open_range j ℓ β m₀ U V.ι Hcut hR
  exact hRestr.trans (Scheme.ker_eq_top_of_isEmpty (V.ι ≫ j))

end
end BiranII.OriginalFirstPrebaseStrictSurfaceOnTau
