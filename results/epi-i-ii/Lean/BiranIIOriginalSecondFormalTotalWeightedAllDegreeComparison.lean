import BiranIIOriginalSecondGenericWeightedDirectImage
import BiranIIOriginalFirstSelectedFormalGenericIso
import BiranIIOriginalSecondFormalGenericFibre
import BiranIIOriginalFirstGenericVerticalIdealUnit
import BiranIINativeGenericWeightedLineDropVertical
import BiranIIOriginalSecondHorizontalRegularAtlas
import BiranIIOriginalFirstWeightedVerticalGlobalAtlas
import BiranIINativeFlatPulledWeightedAllDegreeOverRing
import BiranIIOriginalFirstSelectedFormalTotalIntegral
import BiranIINativeTotalWeightedLineRetainVertical
import BiranIIOriginalSecondFormalTotalIntegral
import BiranIIOriginalSecondFormalGenericWeightedHigherVanishing
import BiranIISecondNativeWholeLineCofinalFrames
import Mathlib.AlgebraicGeometry.Noetherian
/-! Exact original two-stage formal total on the same selected l, with
native horizontal weights and actual retained vertical Q. The actual
ring all-degree comparison of the same marked/away Rees atlas supplies
the full cohomology equivalence H^q(Mtotal)≃H^q(Q⊗K) over the complete
DVR for every q. No higher vanishing or finiteness inferred yet. -/
namespace BiranII.OriginalSecondFormalTotalWeightedAllDegreeComparison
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
open BiranII.OriginalFirstSelectedFormalTotalIntegral BiranII.OriginalSecondFormalTotalIntegral
open BiranII.NativeTotalWeightedLineRetainVertical
open BiranII.NativeFlatPulledAffineChart BiranII.NativeFlatPulledGraphOffNonempty
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj₁" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "oldMark" i:arg => (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark
  (π := π) (p := p) (hbase := hbase) i)
def FormalTotalWeightedAllDegreeComparison (Kη : Type u) [CommRing Kη] {F T : Scheme.{u}}
    (rF : F ⟶ Spec (CommRingCat.of Kη)) (rT : T ⟶ Spec (CommRingCat.of Kη))
    (M : F.Modules) (N : T.Modules) : Prop :=
  let _ : F.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
  let _ : T.Over (Spec (CommRingCat.of Kη)) := ⟨rT⟩
  ∀ degree : ℕ, Nonempty (Cohomology M degree ≃ₗ[Kη] Cohomology N degree)

theorem actual_original_second_formal_total_weighted_all_degree_comparison
    [IsIntegral Y] [Finite (Σ i, Marks i)] [IsSeparated π]
    (hProper : IsProper Pu)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    [Etale (E.ι ≫ mu t)] (hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom qe))
    [DecidableEq (Σ i, Marks i)]
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ)
    (sV : Finset ι) (nV : ι → ℕ) (dir : (Σ i, Marks i) → Fin 2 → k)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    let _S : Scheme.{u} := physicalSecondReesBase R
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let g := l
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
        let K := K₀.comap f
        let JH : G.obj.IdealSheafData := ∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a
        let JV : (Zb).IdealSheafData := ∏ i ∈ sV, (((oldMark i).ker).comap proj₁) ^ nV i
        let cX : X' ⟶ Zb := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
        let pZ : T ⟶ Zb := (f ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t)
        let qV : G.obj ⟶ Zb := G.toFirst ≫ cX
        let toY : T ⟶ Y := pZ ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
        let fY : G.obj ⟶ Y := qV ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
        let Ltrue := siteTensor ((Scheme.Modules.pullback fY).obj D₀) (siteTensor JH.sheaf ((Scheme.Modules.pullback qV).obj JV.sheaf))
        FormalTotalWeightedAllDegreeComparison (PowerSeries k) (pF ≫ pullback.snd pE g) (pullback.snd pE g)
          ((Scheme.Modules.pullback j).obj Ltrue)
          (siteTensor (siteTensor ((Scheme.Modules.pullback toY).obj D₀) ((Scheme.Modules.pullback pZ).obj JV.sheaf)) K.sheaf) := by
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
  let _ : Flat g := inferInstanceAs (Flat l)
  let _ : IsAffineHom g := isAffineHom_of_isAffine g
  let _ : Flat f := inferInstanceAs (Flat (pullback.fst pE g))
  let _ : IsAffineHom f :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback pE g).flip
      (inferInstance : IsAffineHom g)
  have hTInt : IsIntegral T :=
    (actual_original_first_selected_formal_total_integral
      (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
      (I := I) (hI := hI) (avoid := avoid) (owns := owns) t E l hl).2.1
  let _ : IsIntegral T := hTInt
  let _ : IsIntegral (pullback (G.toFirst ≫ pE) g) :=
    (actual_original_second_formal_total_integral
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E l hl V hOwn hOther axis hGraphs).2.1
  have HF : IsPullback j (pF ≫ pullback.snd pE g) (G.toFirst ≫ pE) g :=
    (IsPullback.of_hasPullback G.toFirst f).paste_vert (IsPullback.of_hasPullback pE g)
  let _ : IsIntegral F := IsIntegral.of_isIso HF.isoPullback.inv
  have hqV : j ≫ qV = pF ≫ pZ := by
    calc
      _ = (j ≫ G.toFirst) ≫ cX := (Category.assoc _ _ _).symm
      _ = (pF ≫ f) ≫ cX := congrArg (fun a => a ≫ cX) pullback.condition
      _ = pF ≫ pZ := by simp only [pZ,cX,Category.assoc]
  have hD : j ≫ fY = pF ≫ toY := by
    change j ≫ qV ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k)) =
      pF ≫ pZ ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
    rw [← Category.assoc, hqV, Category.assoc]
  have hV : RegularPrincipalAroundEveryPoint JV :=
    actual_original_first_weighted_vertical_global_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) sV nV
  have hH : RegularPrincipalAroundEveryPoint JH :=
    actual_original_second_horizontal_weighted_ideal_regular_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E s weight dir V hOwn hOther
      (fun a => by obtain ⟨φ,hφ,_⟩ := hGraphs a; exact ⟨φ,hφ⟩)
  have hNe : ((J.comap f).support.compl : Set ↥T).Nonempty := by
    by_cases hne : Nonempty (Σ i, Marks i)
    · let a : Σ i, Marks i := Classical.choice hne
      have hq : qE a ≫ pE = 𝟙 E.toScheme :=
        (actual_original_first_physical_sigma_open_mark_projections
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p)
          (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M E a).2
      let s : Spec (CommRingCat.of (PowerSeries k)) ⟶ T :=
        pullback.lift (g ≫ qE a) (𝟙 _) (by rw [Category.assoc,hq,Category.comp_id,Category.id_comp])
      have hs : s ≫ f = g ≫ qE a := pullback.lift_fst _ _ _
      let Q := nativeFlatPulledAffineChart f (V a)
      have hV : (Q.V.val : Set ↥T).Nonempty := by
        let y : ↥(Spec (CommRingCat.of (PowerSeries k))) := (⊥ : PrimeSpectrum (PowerSeries k))
        refine ⟨s y,?_⟩
        rw [Q.preimage_eq]
        apply (Scheme.Hom.mem_preimage f).mpr
        have hh : g y ∈ (qE a) ⁻¹ᵁ (V a).val := hOwn a (by trivial)
        have hmem := (Scheme.Hom.mem_preimage (qE a)).mp hh
        have hEval : f (s y) = qE a (g y) :=
          (Scheme.Hom.comp_apply s f y).symm.trans
            ((congrArg (fun (u : Spec (CommRingCat.of (PowerSeries k)) ⟶ X') => u y) hs).trans
              (Scheme.Hom.comp_apply g (qE a) y))
        change f (s y) ∈ (V a).val
        rw [hEval]
        exact hmem
      obtain ⟨φ,hJ,hEt⟩ := hGraphs a
      have hφ : φ.Flat := (RingHom.Etale.iff_flat_and_formallyUnramified.mp hEt).1
      exact actual_native_flat_pulled_graph_off_nonempty f J (V a) Q hV
        Γ(E.toScheme,⊤) (axis a) φ hφ hJ
    · let _ : IsEmpty (Σ i, Marks i) := not_nonempty_iff.mp hne
      have htop : J = ⊤ := by
        change (⨅ a, (qE a).ker) = ⊤
        exact top_unique (le_iInf fun a => isEmptyElim a)
      rw [htop,Scheme.IdealSheafData.comap_top,Scheme.IdealSheafData.support_top]
      refine ⟨Classical.choice (inferInstance : Nonempty T),?_⟩
      change Classical.choice (inferInstance : Nonempty T) ∉ (∅ : Set ↥T)
      simp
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
  obtain ⟨hQ,⟨eM⟩⟩ := actual_native_total_weighted_line_retain_vertical
    j pF toY fY qV pZ hD hqV D₀ hD₀ JH hH JV hV hOff
  have hEq : JH.comap j = K.comap pF := by
    change JH.comap j = (K₀.comap f).comap pF
    rw [hJH,← comap_comp,← comap_comp,pullback.condition]
  let Qtotal := siteTensor ((Scheme.Modules.pullback toY).obj D₀) ((Scheme.Modules.pullback pZ).obj JV.sheaf)
  let Mtotal := (Scheme.Modules.pullback j).obj Ltrue
  have hQtotal : HasNativeCofinalFrames Qtotal := hQ
  have hMtotal : HasNativeCofinalFrames Mtotal :=
    actual_second_native_whole_line_cofinal_frames j qV fY D₀ hD₀ JH hH JV hV
  have eM' : Mtotal ≅ siteTensor ((Scheme.Modules.pullback pF).obj Qtotal) (K.comap pF).sheaf := by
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
  exact actual_native_ring_flat_pulled_weighted_all_degree_comparison (PowerSeries k) f G.toFirst J K₀ V W rfl hCov
    c G.offChart hc G.offCartesian Γ(E.toScheme,⊤) axis hGraphs' n hK hKoff
    hNonempty Qtotal hQtotal (pullback.snd pE g) Mtotal hMtotal eM'
end
end BiranII.OriginalSecondFormalTotalWeightedAllDegreeComparison
