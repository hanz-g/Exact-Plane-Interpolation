import BiranIIOriginalSecondRelativeReesMarkedChartSpec
import BiranIIOriginalFirstSelectedFormalGenericFibre
import BiranIIOriginalSecondFormalGenericOff
import BiranIINativeFlatPulledReesIntegral
/-! Genuine second original Rees over the SAME selected E, original l,
same V and actual marked graph ideals. Its true generic fraction fibre
is integral by actual flat affine charts and the original off center.
No separate assumed generic integrality. -/
namespace BiranII.OriginalSecondFormalGenericFibre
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
open BiranII.OriginalFirstSelectedFormalGenericFibre
open BiranII.OriginalSecondFormalGenericOff BiranII.NativeFlatPulledReesIntegral
open BiranII.OriginalSelectedFormalBranchFlat
local notation "L" => (FractionRing (PowerSeries k))
local notation "iL" => (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) L)))
local notation "qe" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)
theorem actual_original_second_formal_generic_fibre_integral
    [IsIntegral Y] [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    [Etale (E.ι ≫ mu t)]
    (hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom qe)) :
    let _S : Scheme.{u} := physicalSecondReesBase R
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let g := iL ≫ l
    let _T := pullback pE g
    let _f := pullback.fst pE g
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
        IsIntegral (pullback (G.toFirst ≫ pE) g) := by
  classical
  intro S X₀ pX X' pE g T f J V U W D qE hOwn hOther G axis hGraphs
  have hEt := (show Etale (E.ι ≫ mu t) from inferInstance)
  let _ : Etale (E.ι ≫ mu t) := hEt
  have hl' : l ≫ (E.ι ≫ mu t) = Spec.map (CommRingCat.ofHom qe) :=
    (Category.assoc _ _ _).symm.trans hl
  let _ : Flat l := actual_selected_formal_branch_flat k (E.ι ≫ mu t) l hl'
  let _ : Flat (iL) := (Flat.SpecMap_iff).mpr
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (PowerSeries k) L))
  let _ : Flat g := inferInstanceAs (Flat (iL ≫ l))
  let _ : IsAffineHom g := isAffineHom_of_isAffine g
  let _ : Flat f := inferInstanceAs (Flat (pullback.fst pE g))
  let _ : IsAffineHom f :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback pE g).flip
      (inferInstance : IsAffineHom g)
  have hInt : IsIntegral T := actual_original_first_selected_formal_generic_fibre_integral
    (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
    (I := I) (hI := hI) (avoid := avoid) (owns := owns) t E l hl
  let _ : IsIntegral T := hInt
  have hNe : ((J.comap f).support.compl : Set ↥T).Nonempty :=
    actual_original_second_formal_generic_off_nonempty
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M E g V hOwn axis hGraphs hInt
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
  let _ : IsIntegral (pullback G.toFirst f) :=
    actual_native_flat_pulled_rees_integral f G.toFirst J V W rfl hCov
      c G.offChart hc G.offCartesian hNe
  have H : IsPullback (pullback.fst G.toFirst f)
      (pullback.snd G.toFirst f ≫ pullback.snd pE g) (G.toFirst ≫ pE) g :=
    (IsPullback.of_hasPullback G.toFirst f).paste_vert (IsPullback.of_hasPullback pE g)
  exact IsIntegral.of_isIso H.isoPullback.hom
end
end BiranII.OriginalSecondFormalGenericFibre
