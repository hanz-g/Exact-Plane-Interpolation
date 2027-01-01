import BiranIIOriginalFirstGluedStandardReesChart
import BiranIIOriginalFirstNativeExceptionalIdealSheaf

/-! The actual global exceptional ideal of the original first family
restricts to the same native exceptional ideal on its marked chart. -/
namespace BiranII.OriginalFirstGlobalExceptionalIdeal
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
theorem actual_first_global_exceptional_ideal_on_original_marked_rees (i : ι) :
    (I.comap proj).comap (leg i) = firstNativeExceptionalIdealSheaf (Jb i) := by
  let S := Polynomial (A i)
  let J := Jb i
  let U : (Xb).Opens := Ub i
  let P : Scheme.{u} := Proj (grade J)
  let l : P ⟶ Zb := leg i
  let q : P ⟶ Spec (CommRingCat.of S) := Proj.toSpecCoeff (R := S) (grade J)
  let jU : Spec (CommRingCat.of S) ⟶ U.toScheme :=
    originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)
  let j : Spec (CommRingCat.of S) ⟶ Xb := jb i
  have H : IsPullback (q ≫ jU) l U.ι proj :=
    actual_original_first_glued_chart_cartesian (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i)
  have hj : jU ≫ U.ι = j :=
    actual_original_first_chart_base_factor_fac (v := v i) (π := π) (hv := hv i)
  have hl : l ≫ proj = q ≫ j :=
    H.w.symm.trans ((Category.assoc q jU U.ι).trans (congrArg (q ≫ ·) hj))
  have hI' : I.comap j = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker := by
    rw [Scheme.Hom.ker_Spec_map]
    change I.comap j = Scheme.IdealSheafData.ofIdealTop
      (((Ideal.Quotient.mk J).ker).map (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom)
    rw [Ideal.mk_ker]
    have hJ : J = (RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom).map
        Polynomial.C ⊔ Ideal.span ({Polynomial.X} : Set S) :=
      actual_first_center_chart_ideal_readback (v := v i) (π := π) (hv := hv i)
        (I := I) (p := p) (hbase := hbase) (i := i) (avoid i) hI (owns i)
    rw [hJ]
    exact actual_original_finite_center_on_own_chart_polynomial
      (v := v i) (π := π) (hv := hv i) (p := p) (hbase := hbase) (i := i)
      (I := I) (avoid := avoid i) (hI := hI) (hp := owns i)
  change (I.comap proj).comap l = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker.comap q
  rw [← Scheme.IdealSheafData.comap_comp, hl, Scheme.IdealSheafData.comap_comp, hI']

end
end BiranII.OriginalFirstGlobalExceptionalIdeal
