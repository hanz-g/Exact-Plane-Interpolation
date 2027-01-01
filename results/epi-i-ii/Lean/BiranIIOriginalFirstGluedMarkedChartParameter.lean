import BiranIIOriginalFirstGluedRelativeGraphSection

/-! Read the actual parameter on the original marked chart itself. No chosen point, section, or
graph image ideal is needed. -/
namespace BiranII.OriginalFirstGluedMarkedChartParameter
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

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_first_glued_marked_chart_parameter (i : ι) :
    leg i ≫ Pu =
      Proj.toSpecCoeff (R := Polynomial (A i)) (grade (Jb i)) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k (A i)))) := by
  let X : Scheme.{u} := Xb
  let Z : Scheme.{u} := Zb
  let P : Scheme.{u} := Proj (grade (Jb i))
  let B : Scheme.{u} := Spec (CommRingCat.of (Polynomial (A i)))
  let K : Scheme.{u} := Spec (CommRingCat.of (Polynomial k))
  let U : X.Opens := Ub i
  let e : P ⟶ Z := leg i
  let d : Z ⟶ X := proj
  let q : P ⟶ B := Proj.toSpecCoeff (R := Polynomial (A i)) (grade (Jb i))
  let c : B ⟶ U.toScheme := originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)
  let j : B ⟶ X := jb i
  let pr : X ⟶ K := pullback.snd π (originalParameterProjection k)
  let ap : B ⟶ K := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k (A i))))
  have H : IsPullback (q ≫ c) e U.ι d :=
    actual_original_first_glued_chart_cartesian (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i)
  have hc : c ≫ U.ι = j := actual_original_first_chart_base_factor_fac
    (v := v i) (π := π) (hv := hv i)
  have he : e ≫ d = q ≫ j :=
    H.w.symm.trans ((Category.assoc q c U.ι).trans
      (congrArg (fun h : B ⟶ X => q ≫ h) hc))
  have hj : j ≫ pr = ap := by
    dsimp only [j, pr, ap, originalSurfaceAffineParameterMap]
    exact pullback.lift_snd _ _ _
  change e ≫ (d ≫ pr) = q ≫ ap
  exact (Category.assoc e d pr).symm.trans
    ((congrArg (· ≫ pr) he).trans
      ((Category.assoc q j pr).trans (congrArg (q ≫ ·) hj)))

end
end BiranII.OriginalFirstGluedMarkedChartParameter
