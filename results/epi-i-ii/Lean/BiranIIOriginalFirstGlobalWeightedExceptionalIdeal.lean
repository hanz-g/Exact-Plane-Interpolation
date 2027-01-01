import BiranIIOriginalFirstGlobalExceptionalIdeal
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! The actual finite weighted product of original labelled ideals on the
original first family, restricted to its own marked Rees arm. -/
namespace BiranII.OriginalFirstGlobalWeightedExceptionalIdeal
open BiranII.OriginalFirstGlobalExceptionalIdeal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open reesAlgebra
open BiranII.OriginalFirstNativeExceptionalIdealSheaf BiranII.OriginalSurfaceAffineLabel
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
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))
local notation "jb" i:arg => (originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))
local notation "Ki" i:arg =>
  (Scheme.Hom.ker (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i))

private theorem marked_structure_arrow (i : ι) :
    (leg i) ≫ proj =
      Proj.toSpecCoeff (R := Polynomial (A i)) (grade (Jb i)) ≫ jb i := by
  let S := Polynomial (A i)
  let P : Scheme.{u} := Proj (grade (Jb i))
  let U : (Xb).Opens := Ub i
  let l : P ⟶ Zb := leg i
  let q : P ⟶ Spec (CommRingCat.of S) := Proj.toSpecCoeff (R := S) (grade (Jb i))
  let jU : Spec (CommRingCat.of S) ⟶ U.toScheme :=
    originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)
  have H : IsPullback (q ≫ jU) l U.ι proj :=
    actual_original_first_glued_chart_cartesian (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i)
  have hj : jU ≫ U.ι = jb i :=
    actual_original_first_chart_base_factor_fac (v := v i) (π := π) (hv := hv i)
  exact H.w.symm.trans ((Category.assoc q jU U.ι).trans (congrArg (q ≫ ·) hj))

theorem actual_first_labelled_exceptional_ideal_on_own_rees (i : ι) :
    ((Ki i).comap proj).comap (leg i) = firstNativeExceptionalIdealSheaf (Jb i) := by
  let S := Polynomial (A i)
  let P : Scheme.{u} := Proj (grade (Jb i))
  let q : P ⟶ Spec (CommRingCat.of S) := Proj.toSpecCoeff (R := S) (grade (Jb i))
  let j : Spec (CommRingCat.of S) ⟶ Xb := jb i
  let l : P ⟶ Zb := leg i
  have hl : l ≫ proj = q ≫ j :=
    marked_structure_arrow (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i
  have hown : (Ki i).comap j = I.comap j :=
    (actual_original_finite_center_on_own_chart (v := v i) (π := π) (hv := hv i)
      (p := p) (hbase := hbase) (i := i) (avoid := avoid i) (I := I) (hI := hI)).symm
  have hq : (Ki i).comap (l ≫ proj) = I.comap (l ≫ proj) := by
    rw [hl, Scheme.IdealSheafData.comap_comp (Ki i) q j,
      Scheme.IdealSheafData.comap_comp I q j, hown]
  change ((Ki i).comap proj).comap l = _
  rw [← Scheme.IdealSheafData.comap_comp (Ki i) l proj,
    hq, Scheme.IdealSheafData.comap_comp I l proj]
  exact actual_first_global_exceptional_ideal_on_original_marked_rees
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i

theorem actual_first_other_labelled_exceptional_ideal_on_rees (i b : ι) (hbi : b ≠ i) :
    ((Ki b).comap proj).comap (leg i) = ⊤ := by
  let S := Polynomial (A i)
  let P : Scheme.{u} := Proj (grade (Jb i))
  let q : P ⟶ Spec (CommRingCat.of S) := Proj.toSpecCoeff (R := S) (grade (Jb i))
  let j : Spec (CommRingCat.of S) ⟶ Xb := jb i
  let l : P ⟶ Zb := leg i
  have hl : l ≫ proj = q ≫ j :=
    marked_structure_arrow (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i
  have hu : (Ki b).comap j = ⊤ := actual_other_surface_zero_mark_unit_on_chart
    (v := v i) (π := π) (hv := hv i) (p := p) (hbase := hbase)
    (i := i) (avoid := avoid i) b hbi
  change ((Ki b).comap proj).comap l = ⊤
  rw [← Scheme.IdealSheafData.comap_comp (Ki b) l proj, hl,
    Scheme.IdealSheafData.comap_comp (Ki b) q j, hu, Scheme.IdealSheafData.comap_top]

theorem actual_first_weighted_exceptional_ideal_on_original_marked_rees
    (s : Finset ι) (weight : ι → ℕ) (i : ι) (hi : i ∈ s) :
    (∏ b ∈ s, ((Ki b).comap proj) ^ weight b).comap (leg i) =
      firstNativeExceptionalIdealSheaf (Jb i) ^ weight i := by
  classical
  rw [Scheme.IdealSheafData.comap_prod]
  simp only [Scheme.IdealSheafData.comap_pow]
  rw [Finset.prod_eq_single i]
  · exact congrArg (fun L : (Proj (grade (Jb i))).IdealSheafData => L ^ weight i)
      (actual_first_labelled_exceptional_ideal_on_own_rees
        (π := π) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i)
  · intro b _ hbi
    rw [actual_first_other_labelled_exceptional_ideal_on_rees
      (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i b hbi]
    exact one_pow _
  · exact fun hn => False.elim (hn hi)

end
end BiranII.OriginalFirstGlobalWeightedExceptionalIdeal
