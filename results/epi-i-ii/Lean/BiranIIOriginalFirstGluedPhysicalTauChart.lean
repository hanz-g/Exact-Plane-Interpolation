import BiranIIOriginalFirstGluedGraphArrow

/-! The actual physical tau chart has an open immersion into the fixed glued first Rees scheme. -/
namespace BiranII.OriginalFirstGluedPhysicalTauChart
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

/-- The native tau chart of the same physical Rees center inside the actual glued scheme. -/
def originalFirstGluedPhysicalTauChart (i : ι) (h : (Polynomial.X : Polynomial (A i)) ∈ Jb i) :
    Spec (CommRingCat.of (Hi i h)) ⟶ Zb :=
  tauι i h ≫ leg i

local notation "cτ" => (originalFirstGluedPhysicalTauChart (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_first_glued_physical_tau_open (i : ι)
    (h : (Polynomial.X : Polynomial (A i)) ∈ Jb i) : IsOpenImmersion (cτ i h) := by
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

open BiranII.OriginalFirstGluedGraphArrow

theorem actual_original_first_glued_graph_factors_physical_tau
    (i : ι) (g : Polynomial (A i) →+* R) (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (hJ : (Jb i).map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) :
    let _ : Algebra (Polynomial (A i)) R := g.toAlgebra
    originalFirstGluedGraphArrow (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hx hJ hreg =
    Spec.map (CommRingCat.ofHom
      (originalFirstGraphTauRingLift (v := v i) (π := π) (hv := hv i) (I := I) g hx hJ hreg).toRingHom) ≫ cτ i hx := by
  let _ : Algebra (Polynomial (A i)) R := g.toAlgebra
  let e : Hi i hx →ₐ[Polynomial (A i)] R :=
    originalFirstGraphTauRingLift (v := v i) (π := π) (hv := hv i) (I := I) g hx hJ hreg
  let f : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (Hi i hx)) :=
    Spec.map (CommRingCat.ofHom e.toRingHom)
  let a : Spec (CommRingCat.of (Hi i hx)) ⟶ Proj (Gri i) := tauι i hx
  let l : Proj (Gri i) ⟶ Zb := leg i
  change (f ≫ a) ≫ l = f ≫ a ≫ l
  exact Category.assoc f a l

end
end BiranII.OriginalFirstGluedPhysicalTauChart
