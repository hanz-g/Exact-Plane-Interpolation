import BiranIIOriginalSecondRelativeReesProper
import BiranIIOriginalFirstRelativeFamilyFlat
import BiranIINativeGroundFlatChartCover

/-! Actual second physical family over the very same common étale principal E is flat. Each true marked Rees component is ground-flat over the original k[τ] by the native flatness lemma; the true off-support chart is identity. Ground-flatness then gives flatness over the SAME original E via the étale graph section. -/
namespace BiranII.OriginalSecondPhysicalFamilyFlat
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


open BiranII.SecondRelativeReesProperCore
open BiranII.OriginalTauRatioGraphPowers

open BiranII.OriginalFirstRelativeFamilyFlat BiranII.NativeBezoutFlatRees
open BiranII.NativeGroundFlatChartCover
theorem actual_original_second_physical_family_flat
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (hEtBase : Etale (E.ι ≫ mu t)) :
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
      let _C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
      let B : (Σ i, Marks i) → CommRingCat.{u} := fun a => Γ(X', U a)
      let _J2 : ∀ a, Ideal (B a) := fun a => originalFirstPhysicalSecondAffineIdeal
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
      let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
      Flat (G.toFirst ≫ pE) ∧
        Flat ((G.toFirst ≫ pE) ≫ (E.ι ≫ mu t)) := by
  intro S X₀ pX X' V U W D qE hOwn hOther G C B J2 pE
  let _ : Flat Pu := actual_original_first_relative_family_flat
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p)
    (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  let _ : Flat pX := inferInstanceAs (Flat (pullback.snd Pu (mu t)))
  let _ : Flat pE := inferInstanceAs (Flat (pullback.snd pX E.ι))
  let _ : Etale (E.ι ≫ mu t) := hEtBase
  let _ : Flat (E.ι ≫ mu t) := (Etale.iff_flat_and_formallyUnramified.mp hEtBase).1
  let qBase : X' ⟶ Spec (CommRingCat.of (Polynomial k)) := pE ≫ (E.ι ≫ mu t)
  let _ : Flat qBase := inferInstanceAs (Flat (pE ≫ (E.ι ≫ mu t)))
  have hCover : W ⊔ (⨆ a, U a) = ⊤ :=
    (actual_original_second_relative_cover_and_overlap_witness
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther).1
  have hMarked (a : Σ i, Marks i) : Flat (D.projection a ≫ (U a).ι ≫ qBase) := by
    let hAff : IsAffineOpen (U a) := (V a).property
    let j : Spec (B a) ⟶ X' := hAff.fromSpec
    let _ : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion hAff.fromSpec)
    let β : CommRingCat.of (Polynomial k) ⟶ B a := Spec.preimage (j ≫ qBase)
    have hβ : Spec.map β = j ≫ qBase := Spec.map_preimage (j ≫ qBase)
    have hF : Flat (j ≫ qBase) := inferInstance
    have hf : β.hom.Flat := (Flat.SpecMap_iff).mp (hβ.symm ▸ hF)
    let pₐ : Proj (grade (J2 a)) ⟶ Spec (B a) :=
      Proj.toSpecCoeff (R := B a) (grade (J2 a))
    have hP : Flat (pₐ ≫ Spec.map β) :=
      actual_native_rees_proj_flat_over_bezout β.hom (J2 a) hf
    have hEq : D.projection a ≫ (U a).ι ≫ qBase = pₐ ≫ Spec.map β := by
      calc
        _ = (pₐ ≫ hAff.isoSpec.inv) ≫ (U a).ι ≫ qBase := rfl
        _ = pₐ ≫ ((hAff.isoSpec.inv ≫ (U a).ι) ≫ qBase) := by simp only [Category.assoc]
        _ = pₐ ≫ (j ≫ qBase) := rfl
        _ = _ := congrArg (pₐ ≫ ·) hβ.symm
    exact hEq.symm ▸ hP
  have hOff : Flat (W.ι ≫ qBase) := inferInstance
  have hG : Flat (G.toFirst ≫ qBase) :=
    actual_flat_ground_of_cartesian_marked_cover G.toFirst qBase U W hCover D.projection
      G.chart G.offChart G.chartCartesian G.offCartesian hMarked hOff
  have hEq : (G.toFirst ≫ pE) ≫ (E.ι ≫ mu t) = G.toFirst ≫ qBase := Category.assoc _ _ _
  have hTotal : Flat ((G.toFirst ≫ pE) ≫ (E.ι ≫ mu t)) := hEq.symm ▸ hG
  exact ⟨actual_flat_of_comp_etale (G.toFirst ≫ pE) (E.ι ≫ mu t) hTotal,hTotal⟩

end
end BiranII.OriginalSecondPhysicalFamilyFlat
