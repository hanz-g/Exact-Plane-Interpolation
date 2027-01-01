import BiranIIOriginalFirstCenterRelativeGlued
import BiranIIOriginalFirstReesGraphTauLift

/-! A graph on an actual selected surface chart gives a lift to the glued
first scheme with the exact blowdown. This does not choose a global roster. -/
namespace BiranII.OriginalFirstGluedGraphArrow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstReesGraphTauLift reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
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

def originalFirstGluedGraphArrow
    (i : ι) (g : Polynomial (A i) →+* R) (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (hJ : (Jb i).map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) : Spec (CommRingCat.of R) ⟶ Zb := by
  let S : Scheme.{u} := Spec (CommRingCat.of R)
  let P : Scheme.{u} := Proj (grade (Jb i))
  let Z : Scheme.{u} := Zb
  let f : S ⟶ P :=
    originalFirstGraphTauArrow (v := v i) (π := π) (hv := hv i) (I := I) g hx hJ hreg
  let q : P ⟶ Z := leg i
  exact f ≫ q

theorem actual_original_first_glued_graph_arrow_blowdown
    (i : ι) (g : Polynomial (A i) →+* R) (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (hJ : (Jb i).map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) :
    originalFirstGluedGraphArrow (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hx hJ hreg ≫ proj =
    Spec.map (CommRingCat.ofHom g) ≫ jb i := by
  let X : Scheme.{u} := Xb
  let Z : Scheme.{u} := Zb
  let U : X.Opens := Ub i
  let B : Scheme.{u} := Spec (CommRingCat.of (Polynomial (A i)))
  let P : Scheme.{u} := Proj (grade (Jb i))
  let S : Scheme.{u} := Spec (CommRingCat.of R)
  let q : P ⟶ B := Proj.toSpecCoeff (R := Polynomial (A i)) (grade (Jb i))
  let c : B ⟶ U.toScheme := originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)
  let j : B ⟶ X := jb i
  let f : S ⟶ P := originalFirstGraphTauArrow (v := v i) (π := π) (hv := hv i) (I := I) g hx hJ hreg
  let ℓ : P ⟶ Z := leg i
  let P0 : Z ⟶ X := proj
  let bg : S ⟶ B := Spec.map (CommRingCat.ofHom g)
  have hp : IsPullback (q ≫ c) ℓ U.ι P0 :=
    actual_original_first_glued_chart_cartesian (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i)
  have hc : c ≫ U.ι = j := actual_original_first_chart_base_factor_fac
    (v := v i) (π := π) (hv := hv i)
  have hh : ℓ ≫ P0 = q ≫ j :=
    hp.w.symm.trans ((Category.assoc q c U.ι).trans
      (congrArg (fun t : B ⟶ X => q ≫ t) hc))
  have hf : f ≫ q = bg :=
    actual_original_first_graph_tau_arrow_projection (v := v i) (π := π) (hv := hv i) (I := I) g hx hJ hreg
  change (f ≫ ℓ) ≫ P0 = bg ≫ j
  exact (Category.assoc f ℓ P0).trans
    ((congrArg (fun t : P ⟶ X => f ≫ t) hh).trans
      ((Category.assoc f q j).symm.trans (congrArg (fun t : S ⟶ B => t ≫ j) hf)))

end
end BiranII.OriginalFirstGluedGraphArrow
