import EPIActualOriginalSecondTotalSmooth
import BiranIIOriginalSecondRelativeReesPhysicalCut
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! On the literal selected residue of the same original second physical
cut, each marked native graph chart stays a smooth surface over k. This
uses the selected base change of the actual chart, not an assertion of
smoothness of the whole central fibre along its attaching seam. -/
namespace EPI.ActualOriginalSecondSelectedMarkedChartSmooth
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

open EPI.ActualNativeSecondGraphProjSmooth EPI.ActualSmoothGroundCartesianMarkedCover
open BiranII.OriginalFirstPhysicalSecondOwnGraphIdeal
open EPI.ActualOriginalFirstTotalSmooth
open BiranII.OriginalSurfaceAffineLabel

open BiranII.OriginalSecondRelativeReesPhysicalCut

theorem actual_original_second_selected_marked_chart_smooth
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (dir : (Σ i, Marks i) → Fin 2 → k)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] :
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
      let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
      let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
      let B : (Σ i, Marks i) → CommRingCat.{u} := fun a => Γ(X', U a)
      let J2 : ∀ a, Ideal (B a) := fun a => originalFirstPhysicalSecondAffineIdeal
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
      let cV : ∀ a, C ⟶ B a := fun a => originalSecondOwnAffineBaseCoeff
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E (V a)
      let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
      let JC : Ideal C := Ideal.span ({uE t} : Set C)
      let K : CommRingCat.{u} := CommRingCat.of (C ⧸ JC)
      let jC : C ⟶ K :=
        ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk JC)
      let sZero : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
      let F : Scheme.{u} := pullback pE sZero
      let fBase : F ⟶ Spec K := pullback.snd pE sZero
      let fCut : F ⟶ X' := pullback.fst pE sZero
      let L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      (∀ a : Σ i, Marks i,
        let axis : Fin 2 → C := fun b => uE (algebraMap k R (dir a b))
        let ev : CommRingCat.of (MvPolynomial (Fin 2) C) ⟶ C :=
          secondOwnGraphEvaluation C axis
        ∃ φ : MvPolynomial (Fin 2) C →+* B a,
          IsPullback (Spec.map ((qE a).appLE (V a).val ⊤ (hOwn a))) (Spec.map (𝟙 C))
            (Spec.map (CommRingCat.ofHom φ)) (Spec.map ev) ∧
          J2 a = (RingHom.ker ev.hom).map φ ∧
          φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = (cV a).hom ∧ φ.Etale ∧ φ.Flat) →
      ∀ (α : K ⟶ CommRingCat.of k) (a : Σ i, Marks i),
        let fZ := L.toFirstZero ≫ fBase
        let Zk := pullback fZ (Spec.map α)
        let cK := pullback.fst fZ (Spec.map α) ≫ L.toTotal
        let j : pullback cK (G.chart a) ⟶ Zk := pullback.fst cK (G.chart a)
        IsOpenImmersion j ∧
          SmoothOfRelativeDimension 2 (j ≫ pullback.snd fZ (Spec.map α)) ∧
          Set.range j = cK ⁻¹' Set.range (G.chart a) := by
  intro S X₀ pX X' V U W D qE hOwn hOther G C uE B J2 cV pE JC K jC sZero F fBase fCut
    L hGraphs α a fZ Zk cK j
  let hAff : IsAffineOpen (U a) := (V a).property
  let jₐ : Spec (B a) ⟶ X' := hAff.fromSpec
  let pₐ : Proj (grade (J2 a)) ⟶ Spec (B a) :=
    Proj.toSpecCoeff (R := B a) (grade (J2 a))
  let axis : Fin 2 → C := fun b => uE (algebraMap k R (dir a b))
  obtain ⟨φ,_hCart,hJ,hCoeff,hEt,_hFlat⟩ := hGraphs a
  have hJ' : J2 a = (RingHom.ker (MvPolynomial.eval axis)).map φ := hJ
  have hNative : SmoothOfRelativeDimension 2 (pₐ ≫ Spec.map (cV a)) := by
    have hR : CommRingCat.ofHom (φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C)) =
        cV a := CommRingCat.hom_ext hCoeff
    change SmoothOfRelativeDimension 2
      (Proj.toSpecCoeff (R := B a) (grade (J2 a)) ≫ Spec.map (cV a))
    rw [← hR]
    exact actual_native_second_graph_proj_smooth_over_coefficient φ hEt axis (J2 a) hJ'
  let _ : SmoothOfRelativeDimension 2 (pₐ ≫ Spec.map (cV a)) := hNative
  let _ : SmoothOfRelativeDimension 0 E.toScheme.isoSpec.inv := inferInstance
  have hP : SmoothOfRelativeDimension 2
      ((pₐ ≫ Spec.map (cV a)) ≫ E.toScheme.isoSpec.inv) :=
    inferInstanceAs (SmoothOfRelativeDimension (2 + 0)
      ((pₐ ≫ Spec.map (cV a)) ≫ E.toScheme.isoSpec.inv))
  have hcV : Spec.map (cV a) = jₐ ≫ pE ≫ E.toScheme.isoSpec.hom := Spec.map_preimage _
  have hBaseArrow : Spec.map (cV a) ≫ E.toScheme.isoSpec.inv = jₐ ≫ pE := by
    rw [hcV]
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hEq : D.projection a ≫ (U a).ι ≫ pE =
      (pₐ ≫ Spec.map (cV a)) ≫ E.toScheme.isoSpec.inv := by
    calc
      _ = (pₐ ≫ hAff.isoSpec.inv) ≫ (U a).ι ≫ pE := rfl
      _ = pₐ ≫ ((hAff.isoSpec.inv ≫ (U a).ι) ≫ pE) := by simp only [Category.assoc]
      _ = pₐ ≫ (jₐ ≫ pE) := rfl
      _ = pₐ ≫ (Spec.map (cV a) ≫ E.toScheme.isoSpec.inv) :=
        congrArg (pₐ ≫ ·) hBaseArrow.symm
      _ = _ := (Category.assoc _ _ _).symm
  have hArrow : G.chart a ≫ (G.toFirst ≫ pE) = D.projection a ≫ (U a).ι ≫ pE := by
    calc
      _ = (G.chart a ≫ G.toFirst) ≫ pE := (Category.assoc _ _ _).symm
      _ = (D.projection a ≫ (U a).ι) ≫ pE :=
        congrArg (· ≫ pE) (G.chartCartesian a).w.symm
      _ = _ := Category.assoc _ _ _
  have hSmooth : SmoothOfRelativeDimension 2 (G.chart a ≫ (G.toFirst ≫ pE)) :=
    (hArrow.trans hEq).symm ▸ hP
  have hChartOpen : IsOpenImmersion (G.chart a) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (G.chartCartesian a) inferInstance
  have H0 : IsPullback L.toTotal fZ (G.toFirst ≫ pE) sZero :=
    L.cartesian.paste_vert (IsPullback.of_hasPullback pE sZero)
  have HK : IsPullback cK (pullback.snd fZ (Spec.map α)) (G.toFirst ≫ pE)
      (Spec.map α ≫ sZero) := (IsPullback.of_hasPullback fZ (Spec.map α)).paste_horiz H0
  have HJ : IsPullback j (pullback.snd cK (G.chart a)) cK (G.chart a) :=
    IsPullback.of_hasPullback cK (G.chart a)
  have HLocal : IsPullback (pullback.snd cK (G.chart a))
      (j ≫ pullback.snd fZ (Spec.map α)) (G.chart a ≫ (G.toFirst ≫ pE))
      (Spec.map α ≫ sZero) := HJ.flip.paste_vert HK
  let _ : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension.{u} 2) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 2
  exact ⟨MorphismProperty.of_isPullback (P := @IsOpenImmersion) HJ.flip hChartOpen,
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension.{u} 2) HLocal hSmooth,
    Scheme.Pullback.range_fst _ _⟩

end
end EPI.ActualOriginalSecondSelectedMarkedChartSmooth
