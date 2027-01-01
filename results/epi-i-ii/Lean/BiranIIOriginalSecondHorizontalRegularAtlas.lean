import BiranIIOriginalSecondHorizontalWeightOnEveryMarkedChart
import BiranIIRegularPrincipalIdealOpenCover
import BiranIIWeightedHorizontalComplement
import BiranIISecondReesPhysicalCutCoverCore
import BiranIISecondGraphIdealRegularAtlas

/-! Actual entire horizontal weighted ideal on its true original marked second Rees chart. -/
namespace BiranII.OriginalSecondHorizontalRegularAtlas
open EPI.ActualNativeRegularIdealPullback
open BiranII.RegularPrincipalIdealOpenCover BiranII.WeightedHorizontalComplement
open BiranII.SecondReesPhysicalCutCoverCore BiranII.SecondGraphIdealRegularAtlas
open BiranII.OriginalSecondPhysicalHorizontalOffSeam BiranII.OffSupportIdealModule
open BiranII.OriginalSecondCutStrictSurfaceIdentity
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

local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))




open BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalFirstPhysicalSecondOwnMarkSplit

open BiranII.OriginalFirstPhysicalSecondAffineRees

open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalAbsoluteFirstCenterOffSupportProj
open reesAlgebra


open BiranII.OriginalSecondOwnAffineReesOffCenterIso BiranII.OpenChartOffSupportSeam

open BiranII.OriginalSecondOwnAffineOffCenterCartesian
open BiranII.OriginalSecondRelativeGlueBase
open BiranII.SecondRelativeReesFixedDiagram

open BiranII.OriginalSecondRelativeReesPhysicalCharts
open BiranII.SecondRelativeReesFixedGluing
open BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalPointedCoordinateGraph

open BiranII.OriginalSecondRelativeReesBlowup
open BiranII.OriginalSecondCenterPhysicalParameterZeroMarks

open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.OriginalSecondRelativeReesPhysicalCutOffChart
open BiranII.OriginalSecondCenterPhysicalParameterZeroCover


open BiranII.OriginalFirstStrictSurfacePhysicalOffCenter
open BiranII.OriginalSecondRelativeReesPhysicalCutOffIso
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstPrebaseSurfaceZeroSection
open BiranII.OriginalAbsoluteFirstCenterCover

local notation "z₀" => (BiranII.OriginalPointedCoordinateGraph.parameterZero (k := k))

open BiranII.OriginalFirstPhysicalSecondOwnMarkCartesian
open BiranII.OriginalFirstPhysicalSecondOwnMarkKernel
open BiranII.OriginalFirstNativeExceptionalIdealSheaf

theorem actual_original_second_horizontal_weighted_ideal_regular_atlas
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = z₀)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    [DecidableEq (Σ i, Marks i)]
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ)
    (dir : (Σ i, Marks i) → Fin 2 → k) :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    ∀ V : (Σ i, Marks i) → X'.affineOpens,
      let U : (Σ i, Marks i) → X'.Opens := fun a => (V a).val
      let W : X'.Opens := originalSecondRelativeOffOpen
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E
      let D : ReesChartData U W := originalSecondRelativePhysicalReesChartData
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := q t r M E
      ∀ (hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V a).val)
        (hOther : ∀ a b, b ≠ a → Disjoint ((V a).val : Set ↥X') (Set.range (qE b))),
      let G : GluedSecondRees D := originalSecondRelativeReesBlowup
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      let JH : G.obj.IdealSheafData :=
        ∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a
      let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
      let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
      let B (a : Σ i, Marks i) : CommRingCat.{u} := Γ(X', U a)
      let J2 (a : Σ i, Marks i) : Ideal (B a) := originalFirstPhysicalSecondAffineIdeal
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
      let axis (a : Σ i, Marks i) (j : Fin 2) : C := uE (algebraMap k R (dir a j))
      ∀ (_hGraph : ∀ a, ∃ φ : MvPolynomial (Fin 2) C →+* B a,
          J2 a = (RingHom.ker (MvPolynomial.eval (axis a))).map φ),
        RegularPrincipalAroundEveryPoint JH := by
  intro S X₀ pX X' V U W D qE hOwn hOther G JH C uE B J2 axis hGraph
  have hloc := BiranII.OriginalSecondHorizontalWeightOnEveryMarkedChart.actual_original_second_horizontal_weighted_ideal_each_marked_chart
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E s weight V hOwn hOther
  have hOp (a : Σ i, Marks i) : IsOpenImmersion (G.chart a) := (hloc a).1
  have hOff : IsOpenImmersion G.offChart :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) G.offCartesian
      (inferInstance : IsOpenImmersion W.ι)
  have hC : W ⊔ (⨆ a, U a) = ⊤ :=
    (actual_original_second_relative_cover_and_overlap_witness
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther).1
  let Cov := actual_rees_physical_cut_open_cover G.toFirst U W hC
    (fun a => (U a).ι) D.projection G.chart G.offChart
    (fun a => (U a).range_ι) G.chartCartesian G.offCartesian hOp hOff
  have hOffD : JH.comap G.offChart = ⊤ := by
    let Q : (Σ i, Marks i) → X'.IdealSheafData := fun a => (qE a).ker
    have hW : G.offChart ≫ G.toFirst = W.ι :=
      G.offCartesian.w.symm.trans (Category.id_comp W.ι)
    have hQ : JH = (∏ a ∈ s, (Q a) ^ weight a).comap G.toFirst := by
      change (∏ a ∈ s, ((Q a).comap G.toFirst) ^ weight a) =
        (∏ a ∈ s, (Q a) ^ weight a).comap G.toFirst
      rw [Scheme.IdealSheafData.comap_prod]
      simp only [Scheme.IdealSheafData.comap_pow]
    rw [hQ, ← Scheme.IdealSheafData.comap_comp, hW]
    refine original_weighted_ideals_on_center_complement Q s weight W.ι ?_
    change W.ι ⁻¹ᵁ W = ⊤
    exact le_antisymm le_top (fun z _ => z.property)
  have hAtlas : ∀ a, RegularPrincipalAroundEveryPoint (JH.comap (Cov.f a)) := by
    intro a
    change Option (Σ i, Marks i) at a
    cases a with
    | none =>
        change RegularPrincipalAroundEveryPoint (JH.comap G.offChart)
        rw [hOffD]
        exact top_ideal_has_regular_principal_atlas W.toScheme
    | some a =>
        change RegularPrincipalAroundEveryPoint (JH.comap (G.chart a))
        have ha : JH.comap (G.chart a) =
            firstNativeExceptionalIdealSheaf (J2 a) ^ (if a ∈ s then weight a else 0) :=
          (hloc a).2
        rw [ha]
        obtain ⟨φ,hφ⟩ := hGraph a
        exact original_graph_exceptional_power_regular (J2 a) (axis a) φ hφ _
  exact regular_principal_ideal_of_actual_open_cover Cov JH hAtlas

end
end BiranII.OriginalSecondHorizontalRegularAtlas
