import BiranIIOriginalSecondRelativeReesMarkedChartSpec
import BiranIIOriginalSecondBaseWeightedMarkedIdeal
import BiranIIWeightedHorizontalComplement
import BiranIINativeFlatPulledWeightedDirectImage
import BiranIIOriginalSelectedFormalBranchFlat
import Mathlib.RingTheory.Localization.FractionRing
/-! The genuine original selected second Rees' horizontal weighted ideal
on the true fraction fibre pushes to the same original weighted marked
ideal on its actual first-family generic base. Both actual inclusions,
same marks and canonical structure direct image preserved. -/
namespace BiranII.OriginalSecondGenericWeightedDirectImage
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

local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSecondOwnAffineReesOffCenterIso BiranII.OpenChartOffSupportSeam

open BiranII.OriginalSecondOwnAffineOffCenterCartesian
open BiranII.OriginalSecondRelativeGlueBase
open BiranII.SecondRelativeReesFixedDiagram

open BiranII.OriginalSecondRelativeReesPhysicalCharts
open BiranII.SecondRelativeReesFixedGluing
open BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalPointedCoordinateGraph

open BiranII.OriginalSecondRelativeReesBlowup


open BiranII.OriginalSecondRelativeReesMarkedChartSpec
open BiranII.OriginalSelectedFormalBranchFlat
local notation "L" => (FractionRing (PowerSeries k))
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open BiranII.OriginalSecondBaseWeightedMarkedIdeal BiranII.WeightedHorizontalComplement
open BiranII.NativeFlatPulledWeightedDirectImage BiranII.NativeIdealDirectImage
theorem actual_original_second_generic_weighted_direct_image
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (g : Spec (CommRingCat.of L) ⟶ E.toScheme) [Flat g] [IsAffineHom g]
    [DecidableEq (Σ i, Marks i)]
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ) :
    let _S : Scheme.{u} := physicalSecondReesBase R
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let _T := pullback pE g
    let f := pullback.fst pE g
    let J : X'.IdealSheafData := Jcenter t r M E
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
      ∀ (axis : (Σ i, Marks i) → Fin 2 → Γ(E.toScheme,⊤))
        (_graphs : ∀ a, ∃ φ : MvPolynomial (Fin 2) Γ(E.toScheme,⊤) →+* Γ(X',(V a).val),
          J.ideal (V a) = (RingHom.ker (MvPolynomial.eval (axis a))).map φ ∧ φ.Etale),
        let _F := pullback G.toFirst f
        let pF := pullback.snd G.toFirst f
        let j := pullback.fst G.toFirst f
        let K₀ : X'.IdealSheafData := ∏ a ∈ s, ((qE a).ker) ^ weight a
        let K := K₀.comap f
        let JH : G.obj.IdealSheafData := ∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a
        let H := JH.comap j
        IsProper pF ∧ IsIso (nativeStructureDirectImage pF) ∧ H.map pF = K ∧
          ∃ e : (pushforward pF).obj H.sheaf ≅ K.sheaf,
            e.hom ≫ K.sheafι ≫ nativeStructureDirectImage pF = (pushforward pF).map H.sheafι := by
  classical
  intro S X₀ pX X' pE T f J V U W D qE hOwn hOther G axis hGraphs F pF j K₀ K JH H
  let _ : Flat f := inferInstanceAs (Flat (pullback.fst pE g))
  let _ : IsAffineHom f :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback pE g).flip
      (inferInstance : IsAffineHom g)
  have hCov : W ⊔ (⨆ a, U a) = ⊤ :=
    (actual_original_second_relative_cover_and_overlap_witness
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther).1
  let c (a : Σ i, Marks i) : Proj (grade (J.ideal (V a))) ⟶ G.obj := G.chart a
  have hc (a : Σ i, Marks i) : IsPullback (Proj.toSpecCoeff (grade (J.ideal (V a))))
      (c a) (V a).property.fromSpec G.toFirst :=
    actual_original_second_rees_marked_chart_over_spec
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther a
  let n (a : Σ i, Marks i) : ℕ := if a ∈ s then weight a else 0
  have hK (a : Σ i, Marks i) : K₀.comap (V a).property.fromSpec =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J.ideal (V a))))).ker ^ n a :=
    actual_original_second_base_weighted_ideal_on_marked_affine
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E s weight (V a) a (hOwn a) (hOther a)
  have hOff : K₀.comap W.ι = ⊤ := by
    refine original_weighted_ideals_on_center_complement (fun a => (qE a).ker) s weight W.ι ?_
    change W.ι ⁻¹ᵁ W = ⊤
    exact le_antisymm le_top (fun z _ => z.property)
  have hGraphs' (a : Σ i, Marks i) : ∃ φ : MvPolynomial (Fin 2) Γ(E.toScheme,⊤) →+* Γ(X',(V a).val),
      J.ideal (V a) = (RingHom.ker (MvPolynomial.eval (axis a))).map φ ∧ φ.Flat := by
    obtain ⟨φ,hφ,hEt⟩ := hGraphs a
    exact ⟨φ,hφ,(RingHom.Etale.iff_flat_and_formallyUnramified.mp hEt).1⟩
  have hJH : JH = K₀.comap G.toFirst := by
    change (∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a) =
      (∏ a ∈ s, ((qE a).ker) ^ weight a).comap G.toFirst
    rw [comap_prod]
    simp only [comap_pow]
  have hEq : H = K.comap pF := by
    change JH.comap j = (K₀.comap f).comap pF
    rw [hJH,← comap_comp,← comap_comp,pullback.condition]
  rw [hEq]
  exact actual_native_flat_pulled_weighted_direct_image f G.toFirst J K₀ V W hCov
    c G.offChart hc G.offCartesian Γ(E.toScheme,⊤) axis hGraphs' n hK hOff
end
end BiranII.OriginalSecondGenericWeightedDirectImage
