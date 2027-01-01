import BiranIIOriginalFirstPrebaseExceptionalFibre

/-! The entire original labelled E_i lies in its own, exact marked
Rees Proj; this supplies the genuine local three-chart cover. -/
namespace BiranII.OriginalFirstPrebaseExceptionalOwnMarkedRees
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

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)


open BiranII.OriginalFirstPrebaseExceptionalFibre

open BiranII.OriginalSurfaceAffineLabel

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)


theorem actual_original_first_prebase_exceptional_factors_own_marked_rees
    (i : ι) :
    ∃ l : pullback uY (p i) ⟶ Proj (Gri i), l ≫ leg i = emb i := by
  let E := pullback uY (p i)
  let e : E ⟶ Zb := emb i
  let κ : E ⟶ Spec (CommRingCat.of k) := pullback.snd uY (p i)
  let U : (Xb).Opens := Ub i
  let a : Spec (CommRingCat.of (Polynomial (A i))) ⟶ U.toScheme :=
    originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)
  let ρ := originalSurfaceAffinePointCoeff (v := v i) (p := p i)
    (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)
  let b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (Polynomial (A i))) :=
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (AlgHom.toRingHom ρ) (0 : k)))
  let c : Proj (Gri i) ⟶ Spec (CommRingCat.of (Polynomial (A i))) :=
    Proj.toSpecCoeff (R := Polynomial (A i)) (Gri i)
  have Ha : IsPullback (c ≫ a) (leg i) U.ι proj :=
    actual_original_first_glued_chart_cartesian (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) (tag i)
  have HE : IsPullback e κ proj (mark i) :=
    actual_original_first_prebase_exceptional_fibre_cartesian (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i
  have ha : a ≫ U.ι = jb i :=
    actual_original_first_chart_base_factor_fac (v := v i) (π := π) (hv := hv i)
  have hb : b ≫ jb i = mark i :=
    actual_affine_zero_mark_is_original_product_mark (v := v i) (p := p i)
      (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)
  have hθ : (b ≫ a) ≫ U.ι = mark i :=
    (Category.assoc b a U.ι).trans ((congrArg (b ≫ ·) ha).trans hb)
  have hc : (κ ≫ (b ≫ a)) ≫ U.ι = e ≫ proj :=
    (Category.assoc κ (b ≫ a) U.ι).trans ((congrArg (κ ≫ ·) hθ).trans HE.w.symm)
  exact ⟨Ha.lift (κ ≫ (b ≫ a)) e hc, Ha.lift_snd _ _ _⟩

end
end BiranII.OriginalFirstPrebaseExceptionalOwnMarkedRees
