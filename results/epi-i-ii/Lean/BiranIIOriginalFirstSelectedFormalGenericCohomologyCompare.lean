import BiranIIOriginalFirstSelectedFormalGenericIso
import BiranIINativeCofinalLineOfficialInvertible
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange

/-! Actual same chosen formal generic first surface T over Frac(k[[t]]),
with literal original projection to arbitrary proper ground Y and pulled
original D₀. Use official faithfully-flat field comparison on the actual
Cartesian square from the already verified iso; no reselected field,
surface, marks or line. All degrees, exact finite and H^q=0 readback. -/
namespace BiranII.OriginalFirstSelectedFormalGenericCohomologyCompare
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalPointedCoordinateGraph BiranII.OriginalFirstSelectedFormalGenericIso
open EPI.ActualOpenDualFrame BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
local notation "L" => (FractionRing (PowerSeries k))
local notation "gk" => (Spec.map (CommRingCat.ofHom (algebraMap k L)))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "iL" => (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) L)))
local notation "qe" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)

theorem actual_original_first_selected_formal_generic_cohomology_compare
    (π : Y ⟶ Spec (CommRingCat.of k))
    {ι : Type w} [Finite ι]
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (I : (pullback π (originalParameterProjection k)).IdealSheafData)
    (hI : I = ⨅ i, (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark
      (π := π) (p := p) (hbase := hbase) i).ker)
    (avoid : ∀ i j, j ≠ i → Disjoint (Set.range (v i)) (Set.range (p j)))
    (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
    {R : Type u} [CommRing R] [Algebra k R]
    (t : R) (E : (Spec (CommRingCat.of R)).Opens)
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    (hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom qe))
    (hProper : IsProper π) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) (d : ℕ) :
    let _X₀ := pullback (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) (mu t)
    let pX := pullback.snd (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) (mu t)
    let _X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let g := iL ≫ l
    let T := pullback pE g
    let pZ := (pullback.fst pE g ≫ pullback.fst pX E.ι) ≫ pullback.fst (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) (mu t)
    let toY : T ⟶ Y := pZ ≫ ((originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) ≫ pullback.fst π (originalParameterProjection k))
    let Qη := (Scheme.Modules.pullback toY).obj D₀
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : T.Over (Spec (CommRingCat.of L)) := ⟨pullback.snd pE g⟩
    (Subsingleton (Cohomology Qη d) ↔ Subsingleton (Cohomology D₀ d)) ∧
    Module.finrank L (Cohomology Qη d) = Module.finrank k (Cohomology D₀ d) ∧
    (Module.Finite k (Cohomology D₀ d) → Module.Finite L (Cohomology Qη d)) := by
  intro X₀ pX X' pE g T pZ toY Qη overY overT
  obtain ⟨e,hL,hY,_hPar⟩ := actual_original_first_selected_formal_generic_iso
    (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
    (I := I) (hI := hI) (avoid := avoid) (owns := owns) t E l hl
  let rT : T ⟶ Spec (CommRingCat.of L) := pullback.snd pE g
  have hPrY : e.hom ≫ pullback.fst π gk = toY := hY
  have hPrT : e.hom ≫ pullback.snd π gk = rT := hL
  have hComm : toY ≫ π = rT ≫ gk := by
    calc
      _ = (e.hom ≫ pullback.fst π gk) ≫ π := congrArg (· ≫ π) hPrY.symm
      _ = e.hom ≫ (pullback.fst π gk ≫ π) := Category.assoc _ _ _
      _ = e.hom ≫ (pullback.snd π gk ≫ gk) := congrArg (e.hom ≫ ·) pullback.condition
      _ = (e.hom ≫ pullback.snd π gk) ≫ gk := (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ gk) hPrT
  have H : IsPullback toY rT π gk := IsPullback.of_iso_pullback ⟨hComm⟩ e hPrY hPrT
  let _ : IsProper π := hProper
  let _ : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace π
  let _ : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated π
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : T.Over (Spec (CommRingCat.of L)) := overT
  let _ : D₀.IsQuasicoherent :=
    (actual_native_cofinal_line_finitePresentation_and_quasicoherent D₀ hD₀).2
  have H' : IsPullback toY (T ↘ Spec (CommRingCat.of L)) (Y ↘ Spec (CommRingCat.of k)) gk := H
  refine ⟨TauCeti.AlgebraicGeometry.subsingleton_cohomology_pullback_iff_of_isPullback H' D₀ d,
    TauCeti.AlgebraicGeometry.finrank_cohomology_pullback_eq_of_isPullback H' D₀ d,?_⟩
  intro hfin
  let _ : Module.Finite k (Cohomology D₀ d) := hfin
  exact TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_pullback_of_isPullback H' D₀ d

end
end BiranII.OriginalFirstSelectedFormalGenericCohomologyCompare
