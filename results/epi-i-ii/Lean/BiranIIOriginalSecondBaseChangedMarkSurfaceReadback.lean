import BiranIIOriginalCommonPrincipalParameterZero
import BiranIIOriginalFirstPhysicalSigmaGoodOpenMarks
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import BiranIINativeSelectedClosedMarkedScalar

/-! The actual same original closed marked roster after any scalar branch of the literal selected E. In particular the formal fraction branch yields the original distinct generic field marks and weighted ideal. No new roster. -/
namespace BiranII.OriginalSecondBaseChangedMarkSurfaceReadback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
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

variable (hI : I = ⨅ i, (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "m" => (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI)
  (avoid := avoid) (owns := owns))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))




open BiranII.OriginalCommonPrincipalParameterZero BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalPointedCoordinateGraph

open BiranII.NativeSelectedClosedMarkedScalar
open scoped BigOperators
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalFirstGluedGraphArrow
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFiniteSurfaceCenterOnOwnChart
theorem actual_original_second_base_changed_mark_surface_readback
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (E : (physicalSecondReesBase R).Opens) {S' : Scheme.{u}} (g : S' ⟶ E.toScheme)
    (a : Σ i, Marks i) :
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let _X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let qE := q t r M E a
    let T := pullback pE g
    let f := pullback.fst pE g
    let pZ := (f ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t)
    let toY := pZ ≫ (originalFirstGluedToProduct
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) ≫ pullback.fst π (originalParameterProjection k))
    ∀ (m' : S' ⟶ T), IsPullback m' g f qE →
      m' ≫ toY = g ≫ E.ι ≫
        Spec.map (CommRingCat.ofHom ((M a.1 a.2).graph.comp (Polynomial.C : A a.1 →+* Polynomial (A a.1)))) ≫ v a.1 := by
  intro X₀ pX X' pE qE T f pZ toY m' hMark
  let entry := M a.1 a.2
  let p₀ := pullback.fst Pu (mu t)
  let p₁ := pullback.fst pX E.ι
  let m₀ := m t r M a
  let proj := originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
    (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  let pY := pullback.fst π (originalParameterProjection k)
  have hxτ : (Polynomial.X : Polynomial (A a.1)) ∈
      originalFirstCenterChartIdeal (v := v a.1) (π := π) (hv := hv a.1) (I := I) :=
    actual_first_center_chart_tau_mem (v := v a.1) (π := π) (hv := hv a.1) (I := I)
      (p := p) (hbase := hbase) (i := a.1) (avoid := avoid a.1) (hI := hI) (hp := owns a.1)
  let Lf := originalFirstGluedGraphArrow (π := π) (A := A) (v := v) (hv := hv) (I := I)
    (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    a.1 entry.graph hxτ entry.centerImage entry.regular
  let jA := originalSurfaceAffineParameterMap (v := v a.1) (π := π) (hv := hv a.1)
  have h₁ : qE ≫ p₁ = E.ι ≫ m₀ :=
    (actual_original_first_physical_sigma_open_mark_projections
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M E a).1
  have h₂ : m₀ ≫ p₀ = Lf :=
    (actual_original_relative_graph_projections (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      a.1 entry.graph hxτ entry.centerImage entry.regular t entry.parameter entry.scalars).1
  have h₃ : Lf ≫ proj = Spec.map (CommRingCat.ofHom entry.graph) ≫ jA :=
    actual_original_first_glued_graph_arrow_blowdown
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) a.1 entry.graph hxτ entry.centerImage entry.regular
  have h₄ : jA ≫ pY = Spec.map (CommRingCat.ofHom (Polynomial.C : A a.1 →+* Polynomial (A a.1))) ≫ v a.1 := by
    dsimp only [jA,pY,originalSurfaceAffineParameterMap]
    exact pullback.lift_fst _ _ _
  have hC : Spec.map (CommRingCat.ofHom entry.graph) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : A a.1 →+* Polynomial (A a.1))) =
      Spec.map (CommRingCat.ofHom (entry.graph.comp Polynomial.C)) := by
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  change m' ≫ ((f ≫ p₁) ≫ p₀) ≫ proj ≫ pY = _
  calc
    _ = (m' ≫ f) ≫ p₁ ≫ p₀ ≫ proj ≫ pY := by simp only [Category.assoc]
    _ = (g ≫ qE) ≫ p₁ ≫ p₀ ≫ proj ≫ pY := congrArg (fun u => u ≫ p₁ ≫ p₀ ≫ proj ≫ pY) hMark.w
    _ = g ≫ (qE ≫ p₁) ≫ p₀ ≫ proj ≫ pY := by simp only [Category.assoc]
    _ = g ≫ (E.ι ≫ m₀) ≫ p₀ ≫ proj ≫ pY :=
      congrArg (fun u => g ≫ u ≫ p₀ ≫ proj ≫ pY) h₁
    _ = g ≫ E.ι ≫ (m₀ ≫ p₀) ≫ proj ≫ pY := by simp only [Category.assoc]
    _ = g ≫ E.ι ≫ Lf ≫ proj ≫ pY :=
      congrArg (fun u => g ≫ E.ι ≫ u ≫ proj ≫ pY) h₂
    _ = g ≫ E.ι ≫ (Lf ≫ proj) ≫ pY := by simp only [Category.assoc]
    _ = g ≫ E.ι ≫ (Spec.map (CommRingCat.ofHom entry.graph) ≫ jA) ≫ pY :=
      congrArg (fun u => g ≫ E.ι ≫ u ≫ pY) h₃
    _ = g ≫ E.ι ≫ Spec.map (CommRingCat.ofHom entry.graph) ≫ (jA ≫ pY) := by
      simp only [Category.assoc]
    _ = g ≫ E.ι ≫ Spec.map (CommRingCat.ofHom entry.graph) ≫
          (Spec.map (CommRingCat.ofHom (Polynomial.C : A a.1 →+* Polynomial (A a.1))) ≫ v a.1) :=
      congrArg (fun u => g ≫ E.ι ≫ Spec.map (CommRingCat.ofHom entry.graph) ≫ u) h₄
    _ = g ≫ E.ι ≫ (Spec.map (CommRingCat.ofHom entry.graph) ≫
          Spec.map (CommRingCat.ofHom (Polynomial.C : A a.1 →+* Polynomial (A a.1)))) ≫ v a.1 := by
      simp only [Category.assoc]
    _ = _ := by rw [hC]

end
end BiranII.OriginalSecondBaseChangedMarkSurfaceReadback
