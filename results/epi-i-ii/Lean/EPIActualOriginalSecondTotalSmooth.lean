import BiranIIOriginalSecondPhysicalFamilyFlat
import BiranIIOriginalPhysicalCommonPrincipalEtaleVerticalSecondReesInput
import EPIActualNativeSecondGraphProjSmooth
import EPIActualOriginalFirstTotalSmooth
import EPIActualSmoothGroundCartesianMarkedCover

/-! Smoothness of the actual second total space over the original ground
field, on the very same chosen principal E, same actual markings and
native Rees cover as the strict proper/flat family. The off-support
chart inherits absolute smoothness from the first étale base change;
the marked charts use the exact graph centre and true coefficient map.
This does not assert smoothness over the degeneration parameter. -/
namespace EPI.ActualOriginalSecondTotalSmooth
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
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff (v := v i) (p := p i)
  (hp := owns i) (π := π) (hv := hv i) (hpk := hbase i))
theorem actual_original_second_total_smooth_over_ground
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (hY : SmoothOfRelativeDimension 2 π)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    (hEta : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (dir : (Σ i, Marks i) → Fin 2 → k)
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
      (∀ a : Σ i, Marks i,
        let axis : Fin 2 → C := fun b => uE (algebraMap k R (dir a b))
        let ev : CommRingCat.of (MvPolynomial (Fin 2) C) ⟶ C :=
          secondOwnGraphEvaluation C axis
        ∃ φ : MvPolynomial (Fin 2) C →+* B a,
          IsPullback (Spec.map ((qE a).appLE (V a).val ⊤ (hOwn a))) (Spec.map (𝟙 C))
            (Spec.map (CommRingCat.ofHom φ)) (Spec.map ev) ∧
          J2 a = (RingHom.ker ev.hom).map φ ∧
          φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = (cV a).hom ∧ φ.Etale ∧ φ.Flat) →
      SmoothOfRelativeDimension 3
        (((G.toFirst ≫ pE) ≫ (E.ι ≫ mu t)) ≫ originalParameterProjection k) := by
  intro S X₀ pX X' V U W D qE hOwn hOther G C uE B J2 cV pE hGraphs
  let aE : E.toScheme ⟶ Spec (CommRingCat.of (Polynomial k)) := E.ι ≫ mu t
  let gE : E.toScheme ⟶ Spec (CommRingCat.of k) := aE ≫ originalParameterProjection k
  let qBase : X' ⟶ Spec (CommRingCat.of k) := pE ≫ gE
  let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
  have hCart : IsPullback c pE Pu aE :=
    (IsPullback.of_hasPullback pX E.ι).paste_horiz (IsPullback.of_hasPullback Pu (mu t))
  let _ : Etale c := MorphismProperty.of_isPullback (P := @Etale) hCart.flip hEtBase
  let _ : SmoothOfRelativeDimension 0 c := inferInstance
  have hFirst : SmoothOfRelativeDimension 3 (Pu ≫ originalParameterProjection k) :=
    actual_original_first_total_smooth_over_ground
      (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) hY coord hKer hEta
  let _ : SmoothOfRelativeDimension 3 (Pu ≫ originalParameterProjection k) := hFirst
  have hC : SmoothOfRelativeDimension 3 (c ≫ (Pu ≫ originalParameterProjection k)) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 3) (c ≫ (Pu ≫ originalParameterProjection k)))
  have hEqBase : c ≫ (Pu ≫ originalParameterProjection k) = qBase :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ originalParameterProjection k) hCart.w).trans (Category.assoc _ _ _))
  let _ : SmoothOfRelativeDimension 3 qBase := hEqBase ▸ hC
  let _ : SmoothOfRelativeDimension 1 (originalParameterProjection k) := by
    change SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)))
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    simp_rw [ConcreteCategory.hom_ofHom, ← Polynomial.algebraMap_eq,
      RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1)
      (MvPolynomial.uniqueAlgEquiv k (Fin 1))
  let _ : Etale aE := hEtBase
  let _ : SmoothOfRelativeDimension 0 aE := inferInstance
  let _ : SmoothOfRelativeDimension 1 gE :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (aE ≫ originalParameterProjection k))
  let gC : Spec C ⟶ Spec (CommRingCat.of k) := E.toScheme.isoSpec.inv ≫ gE
  let _ : SmoothOfRelativeDimension 0 E.toScheme.isoSpec.inv := inferInstance
  let _ : SmoothOfRelativeDimension 1 gC :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (E.toScheme.isoSpec.inv ≫ gE))
  have hCover : W ⊔ (⨆ a, U a) = ⊤ :=
    (actual_original_second_relative_cover_and_overlap_witness
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther).1
  have hMarked (a : Σ i, Marks i) :
      SmoothOfRelativeDimension 3 (D.projection a ≫ (U a).ι ≫ qBase) := by
    let hAff : IsAffineOpen (U a) := (V a).property
    let j : Spec (B a) ⟶ X' := hAff.fromSpec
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
    have hP : SmoothOfRelativeDimension 3 ((pₐ ≫ Spec.map (cV a)) ≫ gC) :=
      inferInstanceAs (SmoothOfRelativeDimension (2 + 1) ((pₐ ≫ Spec.map (cV a)) ≫ gC))
    have hcV : Spec.map (cV a) = j ≫ pE ≫ E.toScheme.isoSpec.hom := Spec.map_preimage _
    have hBaseArrow : Spec.map (cV a) ≫ gC = j ≫ qBase := by
      calc
        _ = (j ≫ pE ≫ E.toScheme.isoSpec.hom) ≫ (E.toScheme.isoSpec.inv ≫ gE) :=
          congrArg (· ≫ gC) hcV
        _ = j ≫ pE ≫ gE := by simp only [Category.assoc,Iso.hom_inv_id_assoc]
        _ = _ := rfl
    have hEq : D.projection a ≫ (U a).ι ≫ qBase =
        (pₐ ≫ Spec.map (cV a)) ≫ gC := by
      calc
        _ = (pₐ ≫ hAff.isoSpec.inv) ≫ (U a).ι ≫ qBase := rfl
        _ = pₐ ≫ ((hAff.isoSpec.inv ≫ (U a).ι) ≫ qBase) := by simp only [Category.assoc]
        _ = pₐ ≫ (j ≫ qBase) := rfl
        _ = pₐ ≫ (Spec.map (cV a) ≫ gC) := congrArg (pₐ ≫ ·) hBaseArrow.symm
        _ = _ := (Category.assoc _ _ _).symm
    exact hEq.symm ▸ hP
  have hOff : SmoothOfRelativeDimension 3 (W.ι ≫ qBase) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 3) (W.ι ≫ qBase))
  have hG : SmoothOfRelativeDimension 3 (G.toFirst ≫ qBase) :=
    actual_smooth_ground_of_cartesian_marked_cover 3 G.toFirst qBase U W hCover D.projection
      G.chart G.offChart G.chartCartesian G.offCartesian hMarked hOff
  change SmoothOfRelativeDimension 3 (((G.toFirst ≫ pE) ≫ aE) ≫ originalParameterProjection k)
  rw [Category.assoc,Category.assoc]
  exact hG

end
end EPI.ActualOriginalSecondTotalSmooth
