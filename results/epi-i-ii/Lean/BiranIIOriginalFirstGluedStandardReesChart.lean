import BiranIIOriginalFirstGluedRelativeGraphSection

/-! A genuine standard chart of the actual first relative gluing,
including either variable denominator. Its original structural arrow
to the surface product and parameter line is retained verbatim. -/
namespace BiranII.OriginalFirstGluedStandardReesChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection reesAlgebra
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
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))
local notation "tauι" i:arg h:arg => (Proj.awayι (Gri i) (reesAlgebra.monomialDegreeOne h)
  (reesAlgebra.monomialDegreeOne_mem_grade h) (by decide : 0 < (1 : ℕ)))

/-- The native standard chart of the same physical Rees center inside the actual glued scheme. -/
def originalFirstGluedStandardReesChart (i : ι) {x : Polynomial (A i)} (h : x ∈ Jb i) :
    Spec (CommRingCat.of (Hi i h)) ⟶ Zb :=
  tauι i h ≫ leg i

local notation "cτ" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_first_glued_standard_rees_open (i : ι)
    {x : Polynomial (A i)} (h : x ∈ Jb i) : IsOpenImmersion (cτ i h) := by
  let U : (Xb).Opens := Ub i
  let P : Scheme.{u} := Proj (Gri i)
  let l : P ⟶ Zb := leg i
  let q : P ⟶ Spec (CommRingCat.of (Polynomial (A i))) :=
    Proj.toSpecCoeff (R := Polynomial (A i)) (Gri i)
  let c : Spec (CommRingCat.of (Polynomial (A i))) ⟶ U.toScheme :=
    originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)
  let b : Spec (CommRingCat.of (Hi i h)) ⟶ P := tauι i h
  have H : IsPullback (q ≫ c) l U.ι proj :=
    actual_original_first_glued_chart_cartesian (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i)
  let _ : IsOpenImmersion l :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) H (inferInstance : IsOpenImmersion U.ι)
  let _ : IsOpenImmersion b := by
    change IsOpenImmersion (tauι i h)
    infer_instance
  change IsOpenImmersion (b ≫ l)
  infer_instance


theorem actual_original_first_glued_standard_rees_over_product
    (i : ι) {x : Polynomial (A i)} (h : x ∈ Jb i) :
    cτ i h ≫ proj = Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (A i)) (Hi i h))) ≫ jb i := by
  let U : (Xb).Opens := Ub i
  let P : Scheme.{u} := Proj (Gri i)
  let l : P ⟶ Zb := leg i
  let q : P ⟶ Spec (CommRingCat.of (Polynomial (A i))) :=
    Proj.toSpecCoeff (R := Polynomial (A i)) (Gri i)
  let jU : Spec (CommRingCat.of (Polynomial (A i))) ⟶ U.toScheme :=
    originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)
  let j : Spec (CommRingCat.of (Polynomial (A i))) ⟶ Xb := jb i
  let b : Spec (CommRingCat.of (Hi i h)) ⟶ P := tauι i h
  let c : Spec (CommRingCat.of (Hi i h)) ⟶ Spec (CommRingCat.of (Polynomial (A i))) :=
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (A i)) (Hi i h)))
  have H : IsPullback (q ≫ jU) l U.ι proj :=
    actual_original_first_glued_chart_cartesian (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i)
  have hj : jU ≫ U.ι = j :=
    actual_original_first_chart_base_factor_fac (v := v i) (π := π) (hv := hv i)
  have hq : b ≫ q = c :=
    Proj.awayι_toSpecCoeff (R := Polynomial (A i)) (Gri i)
      (reesAlgebra.monomialDegreeOne_mem_grade h) (by decide : 0 < (1 : ℕ))
  have hl : l ≫ proj = q ≫ j :=
    H.w.symm.trans ((Category.assoc q jU U.ι).trans (congrArg (q ≫ ·) hj))
  calc
    (b ≫ l) ≫ proj = b ≫ l ≫ proj := Category.assoc _ _ _
    _ = b ≫ q ≫ j := congrArg (b ≫ ·) hl
    _ = (b ≫ q) ≫ j := (Category.assoc _ _ _).symm
    _ = c ≫ j := congrArg (· ≫ j) hq

theorem actual_original_first_glued_standard_rees_over_parameter
    (i : ι) {x : Polynomial (A i)} (h : x ∈ Jb i) :
    let Pu := originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    let a : Polynomial k →+* Hi i h :=
      (algebraMap (Polynomial (A i)) (Hi i h)).comp (Polynomial.mapRingHom (algebraMap k (A i)))
    cτ i h ≫ Pu = Spec.map (CommRingCat.ofHom a) := by
  intro Pu a
  let r := pullback.snd π (originalParameterProjection k)
  let z := Polynomial.mapRingHom (algebraMap k (A i))
  let b : Spec (CommRingCat.of (Hi i h)) ⟶ Spec (CommRingCat.of (Polynomial (A i))) :=
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (A i)) (Hi i h)))
  have hJ : jb i ≫ r = Spec.map (CommRingCat.ofHom z) := by
    dsimp only [r, z, originalSurfaceAffineParameterMap]
    exact pullback.lift_snd _ _ _
  have ht : cτ i h ≫ proj = b ≫ jb i :=
    actual_original_first_glued_standard_rees_over_product (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i h
  have hEnd : b ≫ Spec.map (CommRingCat.ofHom z) = Spec.map (CommRingCat.ofHom a) := by
    change Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (A i)) (Hi i h))) ≫
      Spec.map (CommRingCat.ofHom z) = _
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, a, z]
  change cτ i h ≫ proj ≫ r = _
  exact (Category.assoc (cτ i h) proj r).symm.trans
    ((congrArg (· ≫ r) ht).trans
      ((Category.assoc b (jb i) r).trans ((congrArg (b ≫ ·) hJ).trans hEnd)))

end
end BiranII.OriginalFirstGluedStandardReesChart
