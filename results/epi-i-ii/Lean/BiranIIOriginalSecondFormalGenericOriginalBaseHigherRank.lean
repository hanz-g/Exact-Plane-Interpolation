import BiranIIOriginalSecondGenericWeightedDirectImage
import BiranIIOriginalFirstSelectedFormalGenericIso
import BiranIIOriginalSecondFormalGenericFibre
import BiranIIOriginalFirstGenericVerticalIdealUnit
import BiranIINativeGenericWeightedLineDropVertical
import BiranIIOriginalSecondHorizontalRegularAtlas
import BiranIIOriginalFirstWeightedVerticalGlobalAtlas
import BiranIINativeFlatPulledWeightedAllDegreeOverRing
import BiranIIOriginalSecondBaseChangedWeightedMarkRoster
import BiranIINativeFiniteClosedMarkedBaseHigherCohomology
import BiranIIOriginalFirstSelectedFormalGenericCohomologyCompare
import BiranIIOriginalSecondFormalGenericWeightedHigherVanishing
import BiranIISecondNativeWholeLineCofinalFrames
import Mathlib.AlgebraicGeometry.Noetherian
/-! For the signed weighted line on the generic fibre of a proper Y, use the flat pullback of the marked atlas and the comparison in every degree. Removing the finite closed marked ideal preserves higher cohomology. Field base change on T gives equality of the higher dimensions, including possibly nonzero H². Finiteness transfers from the base. -/
namespace BiranII.OriginalSecondFormalGenericOriginalBaseHigherRank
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
local notation "iL" => (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) L)))
local notation "qe" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open BiranII.OriginalSecondBaseWeightedMarkedIdeal BiranII.WeightedHorizontalComplement
open BiranII.NativeFlatPulledWeightedDirectImage BiranII.NativeIdealDirectImage
open BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstSelectedFormalGenericIso BiranII.OriginalFirstSelectedFormalGenericFibre
open BiranII.OriginalFormalFractionParameter BiranII.OriginalSecondFormalGenericFibre
open BiranII.OriginalSecondFormalGenericOff BiranII.OriginalFirstGenericVerticalIdealUnit
open BiranII.OriginalSecondGenericWeightedDirectImage BiranII.NativeGenericWeightedLineDropVertical
open BiranII.NativeWeightedLineDirectImage BiranII.NativeFlatPulledReesCharts
open BiranII.OriginalSecondHorizontalRegularAtlas BiranII.OriginalFirstWeightedVerticalGlobalAtlas
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open EPI.ActualSiteTensorSection
open BiranII.NativeFlatPulledWeightedAllDegreeOverRing BiranII.SecondNativeWholeLineCofinalFrames
open BiranII.OriginalSecondBaseChangedWeightedMarkRoster BiranII.NativeFiniteClosedMarkedBaseHigherCohomology
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj₁" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "oldMark" i:arg => (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark
  (π := π) (p := p) (hbase := hbase) i)
def FormalGenericOriginalBaseHigherRankData (k Kη : Type u) [Field k] [Field Kη] {F Y : Scheme.{u}}
    (rF : F ⟶ Spec (CommRingCat.of Kη)) (π : Y ⟶ Spec (CommRingCat.of k))
    (M : F.Modules) (D₀ : Y.Modules) (d : ℕ) : Prop :=
  let _ : F.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  Module.finrank Kη (Cohomology M (d+2)) = Module.finrank k (Cohomology D₀ (d+2)) ∧
    (Module.Finite k (Cohomology D₀ (d+2)) → Module.Finite Kη (Cohomology M (d+2)))

theorem actual_original_second_formal_generic_original_base_higher_rank
    [IsIntegral Y] [Finite (Σ i, Marks i)] [IsSeparated π]
    (hProper : IsProper Pu) (hπ : IsProper π)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    [Etale (E.ι ≫ mu t)] (hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom qe))
    [DecidableEq (Σ i, Marks i)]
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ)
    (sV : Finset ι) (nV : ι → ℕ) (dir : (Σ i, Marks i) → Fin 2 → k)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) (d : ℕ) :
    let _S : Scheme.{u} := physicalSecondReesBase R
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let g := iL ≫ l
    let T := pullback pE g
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
      let axis (a : Σ i, Marks i) (u : Fin 2) : Γ(E.toScheme,⊤) :=
        (originalPrincipalRatioCoeff E).hom (algebraMap k R (dir a u))
      ∀ (_graphs : ∀ a, ∃ φ : MvPolynomial (Fin 2) Γ(E.toScheme,⊤) →+* Γ(X',(V a).val),
          J.ideal (V a) = (RingHom.ker (MvPolynomial.eval (axis a))).map φ ∧ φ.Etale),
        let _F := pullback G.toFirst f
        let pF := pullback.snd G.toFirst f
        let j := pullback.fst G.toFirst f
        let K₀ : X'.IdealSheafData := ∏ a ∈ s, ((qE a).ker) ^ weight a
        let _K := K₀.comap f
        let JH : G.obj.IdealSheafData := ∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a
        let JV : (Zb).IdealSheafData := ∏ i ∈ sV, (((oldMark i).ker).comap proj₁) ^ nV i
        let cX : X' ⟶ Zb := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
        let pZ : T ⟶ Zb := (f ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t)
        let qV : G.obj ⟶ Zb := G.toFirst ≫ cX
        let _toY : T ⟶ Y := pZ ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
        let fY : G.obj ⟶ Y := qV ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
        let Ltrue := siteTensor ((Scheme.Modules.pullback fY).obj D₀) (siteTensor JH.sheaf ((Scheme.Modules.pullback qV).obj JV.sheaf))
        FormalGenericOriginalBaseHigherRankData k L (pF ≫ pullback.snd pE g) π
          ((Scheme.Modules.pullback j).obj Ltrue) D₀ d := by
  classical
  intro S X₀ pX X' pE g T f J V U W D qE hOwn hOther G axis hGraphs F pF j K₀ K JH JV cX pZ qV toY fY Ltrue
  let _ : IsProper Pu := hProper
  let _ : IsProper pX := inferInstanceAs (IsProper (pullback.snd Pu (mu t)))
  let _ : IsProper pE := inferInstanceAs (IsProper (pullback.snd pX E.ι))
  let _ : IsProper (pullback.snd pE g) := inferInstanceAs (IsProper (pullback.snd pE g))
  let _ : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd pE g)
  have hl' : l ≫ (E.ι ≫ mu t) = Spec.map (CommRingCat.ofHom qe) :=
    (Category.assoc _ _ _).symm.trans hl
  let _ : Flat l := actual_selected_formal_branch_flat k (E.ι ≫ mu t) l hl'
  let _ : Flat iL := (Flat.SpecMap_iff).mpr
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (PowerSeries k) L))
  let _ : Flat g := inferInstanceAs (Flat (iL ≫ l))
  let _ : IsAffineHom g := isAffineHom_of_isAffine g
  let _ : Flat f := inferInstanceAs (Flat (pullback.fst pE g))
  let _ : IsAffineHom f :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback pE g).flip
      (inferInstance : IsAffineHom g)
  have hTInt : IsIntegral T := actual_original_first_selected_formal_generic_fibre_integral
    (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
    (I := I) (hI := hI) (avoid := avoid) (owns := owns) t E l hl
  let _ : IsIntegral T := hTInt
  let _ : IsIntegral (pullback (G.toFirst ≫ pE) g) :=
    actual_original_second_formal_generic_fibre_integral
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E l hl V hOwn hOther axis hGraphs
  have HF : IsPullback j (pF ≫ pullback.snd pE g) (G.toFirst ≫ pE) g :=
    (IsPullback.of_hasPullback G.toFirst f).paste_vert (IsPullback.of_hasPullback pE g)
  let _ : IsIntegral F := IsIntegral.of_isIso HF.isoPullback.inv
  obtain ⟨_e,_hL,_hY,hPar⟩ := actual_original_first_selected_formal_generic_iso
    (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
    (I := I) (hI := hI) (avoid := avoid) (owns := owns) t E l hl
  have hqV : j ≫ qV = pF ≫ pZ := by
    calc
      _ = (j ≫ G.toFirst) ≫ cX := (Category.assoc _ _ _).symm
      _ = (pF ≫ f) ≫ cX := congrArg (fun a => a ≫ cX) pullback.condition
      _ = pF ≫ pZ := by simp only [pZ,cX,Category.assoc]
  have hD : j ≫ fY = pF ≫ toY := by
    change j ≫ qV ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k)) =
      pF ≫ pZ ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
    rw [← Category.assoc, hqV, Category.assoc]
  have hAwayMap : (j ≫ qV) ≫ Pu = (pF ≫ pullback.snd pE g) ≫ formalFractionParameter k := by
    calc
      _ = (pF ≫ pZ) ≫ Pu := congrArg (· ≫ Pu) hqV
      _ = pF ≫ (pZ ≫ Pu) := Category.assoc _ _ _
      _ = pF ≫ (pullback.snd pE g ≫ formalFractionParameter k) :=
        congrArg (pF ≫ ·) hPar
      _ = _ := (Category.assoc _ _ _).symm
  have hAway : Disjoint (Set.range ((j ≫ qV) ≫ Pu)) (Set.range (parameterZero (k := k))) := by
    rw [hAwayMap,Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ hx
    apply Set.disjoint_left.mp (actual_formal_fraction_parameter_away k) _ hx
    exact ⟨(pF ≫ pullback.snd pE g) x,
      (Scheme.Hom.comp_apply (pF ≫ pullback.snd pE g) (formalFractionParameter k) x).symm⟩
  have hVunit : JV.comap (j ≫ qV) = ⊤ :=
    actual_original_first_vertical_ideal_unit_away_parameter
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) (j ≫ qV) hAway sV nV
  have hV : RegularPrincipalAroundEveryPoint JV :=
    actual_original_first_weighted_vertical_global_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) sV nV
  have hH : RegularPrincipalAroundEveryPoint JH :=
    actual_original_second_horizontal_weighted_ideal_regular_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E s weight dir V hOwn hOther
      (fun a => by obtain ⟨φ,hφ,_⟩ := hGraphs a; exact ⟨φ,hφ⟩)
  have hNe : ((J.comap f).support.compl : Set ↥T).Nonempty :=
    actual_original_second_formal_generic_off_nonempty
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M E g V hOwn axis hGraphs hTInt
  let W' := f ⁻¹ᵁ W
  have hW' : W' = (J.comap f).support.compl := by
    change f ⁻¹ᵁ W = _
    rw [show W = J.support.compl from rfl,Scheme.IdealSheafData.support_comap]
    rfl
  have hNonempty := hNe
  obtain ⟨x,hx⟩ := hNe
  let y : W'.toScheme := ⟨x,hW'.symm ▸ hx⟩
  obtain ⟨ofF,hoff,_hP,_hCart⟩ :=
    actual_native_pulled_rees_off_chart f G.toFirst W G.offChart G.offCartesian
  have hJH : JH = K₀.comap G.toFirst := by
    change (∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a) =
      (∏ a ∈ s, ((qE a).ker) ^ weight a).comap G.toFirst
    rw [comap_prod]
    simp only [comap_pow]
  have hKoff : K₀.comap W.ι = ⊤ := by
    refine original_weighted_ideals_on_center_complement (fun a => (qE a).ker) s weight W.ι ?_
    change W.ι ⁻¹ᵁ W = ⊤
    exact le_antisymm le_top (fun z _ => z.property)
  have hOff : ∃ x : F, j x ∉ JH.support := by
    refine ⟨ofF y,?_⟩
    have h₁ : JH.comap G.offChart = ⊤ := by
      rw [hJH,← comap_comp,G.offCartesian.w.symm.trans (Category.id_comp W.ι),hKoff]
    have h₂ : JH.comap (ofF ≫ j) = ⊤ := by rw [hoff,comap_comp,h₁,comap_top]
    exact (Scheme.IdealSheafData.comap_eq_top_iff JH (ofF ≫ j)).mp h₂ |>
      fun h => (Scheme.Hom.mem_preimage (ofF ≫ j)).mp (h.ge (TopologicalSpace.Opens.mem_top y))
  obtain ⟨eM⟩ := actual_native_generic_weighted_line_drop_vertical
    j pF toY fY qV hD D₀ hD₀ JH hH JV hV hOff hVunit
  have hEq : JH.comap j = K.comap pF := by
    change JH.comap j = (K₀.comap f).comap pF
    rw [hJH,← comap_comp,← comap_comp,pullback.condition]
  let Qη := (Scheme.Modules.pullback toY).obj D₀
  let Mη := (Scheme.Modules.pullback j).obj Ltrue
  have hQη : HasNativeCofinalFrames Qη := pullback_hasNativeCofinalFrames toY D₀ hD₀
  have hMη : HasNativeCofinalFrames Mη :=
    actual_second_native_whole_line_cofinal_frames j qV fY D₀ hD₀ JH hH JV hV
  have eM' : Mη ≅ siteTensor ((Scheme.Modules.pullback pF).obj Qη) (K.comap pF).sheaf := by
    rw [← hEq]
    exact eM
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
  have hGraphs' (a : Σ i, Marks i) : ∃ φ : MvPolynomial (Fin 2) Γ(E.toScheme,⊤) →+* Γ(X',(V a).val),
      J.ideal (V a) = (RingHom.ker (MvPolynomial.eval (axis a))).map φ ∧ φ.Flat := by
    obtain ⟨φ,hφ,hEt⟩ := hGraphs a
    exact ⟨φ,hφ,(RingHom.Etale.iff_flat_and_formallyUnramified.mp hEt).1⟩
  let rT : T ⟶ Spec (CommRingCat.of L) := pullback.snd pE g
  let _ : T.Over (Spec (CommRingCat.of L)) := ⟨rT⟩
  let _ : F.Over (Spec (CommRingCat.of L)) := ⟨pF ≫ rT⟩
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  obtain ⟨eW⟩ := actual_native_ring_flat_pulled_weighted_all_degree_comparison L f G.toFirst J K₀ V W rfl hCov
    c G.offChart hc G.offCartesian Γ(E.toScheme,⊤) axis hGraphs' n hK hKoff
    hNonempty Qη hQη rT Mη hMη eM' (d+2)
  obtain ⟨mSel,hmSel,hd,hKsel⟩ := actual_original_second_base_changed_weighted_mark_roster
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E g s weight V hOwn hOther
  have hClosed : ∀ a, IsClosedImmersion (mSel a) := fun a => (hmSel a).2.2.1
  have hK' : K = ∏ a ∈ s, (mSel a).ker ^ weight a := hKsel
  obtain ⟨eC,_he⟩ := actual_native_finite_closed_marked_base_higher_cohomology
    (k := L) rT s mSel hClosed hd weight K hK' Qη hQη d
  have hBase := BiranII.OriginalFirstSelectedFormalGenericCohomologyCompare.actual_original_first_selected_formal_generic_cohomology_compare
    π p hbase A v hv I hI avoid owns t E l hl hπ D₀ hD₀ (d+2)
  let eCoh := eW.trans eC
  change Module.finrank L (Cohomology Mη (d+2)) = Module.finrank k (Cohomology D₀ (d+2)) ∧
    (Module.Finite k (Cohomology D₀ (d+2)) → Module.Finite L (Cohomology Mη (d+2)))
  refine ⟨eCoh.finrank_eq.trans hBase.2.1,?_⟩
  intro hfin
  let _ : Module.Finite L (Cohomology Qη (d+2)) := hBase.2.2 hfin
  exact Module.Finite.equiv eCoh.symm
end
end BiranII.OriginalSecondFormalGenericOriginalBaseHigherRank
