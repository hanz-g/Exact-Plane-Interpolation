import EPIActualOriginalSecondSelectedMarkedChartSmooth
import EPIActualSelectedOffFirstLocalModel

/-! Actual whole selected second central fibre: cover every point by a
smooth surface model or an étale chart to the literal original two-factor
node. The marked charts and the off-center lift of the original first
fibre use the very same G, L, E, selected residue and original marking
data. No new projective or local model hypothesis. -/
namespace EPI.ActualOriginalSecondSelectedLocalModelCover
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

open BiranII.OriginalSecondRelativeReesPhysicalCut


open BiranII.OriginalSecondCenterPhysicalParameterZeroCover
open BiranII.OriginalSecondRelativeReesPhysicalCutOffIso
open BiranII.OriginalFirstPhysicalZeroBaseChange
open EPI.ActualOriginalSecondSelectedMarkedChartSmooth
open EPI.ActualOriginalFirstZeroFibreLocalModelCover
open EPI.ActualSelectedOffFirstLocalModel

theorem actual_original_second_selected_local_model_cover
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (hY : SmoothOfRelativeDimension 2 π)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    (hEta : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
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
      let g : CommRingCat.of k ⟶ K :=
        ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
          ((Ideal.Quotient.mk JC).comp (uE.comp (algebraMap k R)))
      ∀ (α : K ⟶ CommRingCat.of k),
        g ≫ α = 𝟙 (CommRingCat.of k) →
        Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r) →
        let fZ := L.toFirstZero ≫ fBase
        let Zk := pullback fZ (Spec.map α)
        ∀ z : ↥Zk, NativeCentralLocalChartAt k (pullback.snd fZ (Spec.map α)) z := by
  intro S X₀ pX X' V U W D qE hOwn hOther G C uE B J2 cV pE JC K jC sZero F fBase fCut L
    hGraphs g α hα _hResidue fZ Zk z
  let aK := pullback.fst fZ (Spec.map α)
  let cK := aK ≫ L.toTotal
  let zG : ↥G.obj := cK z
  let zPhys : ↥F := L.toFirstZero (aK z)
  let x : ↥X' := G.toFirst zG
  have hCartPt : x = fCut zPhys :=
    (Scheme.Hom.comp_apply L.toTotal G.toFirst (aK z)).symm.trans
      ((congrArg (fun f : L.obj ⟶ X' => f (aK z)) L.cartesian.w).trans
        (Scheme.Hom.comp_apply L.toFirstZero fCut (aK z)))
  have hCover : W ⊔ (⨆ a, U a) = ⊤ :=
    (actual_original_second_relative_cover_and_overlap_witness
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther).1
  have hMem : x ∈ W ⊔ (⨆ a, U a) := by rw [hCover]; exact TopologicalSpace.Opens.mem_top _
  rcases TopologicalSpace.Opens.mem_sup.mp hMem with hOffX | hMarkedX
  · let J₀ : F.IdealSheafData := (Jcenter t r M E).comap fCut
    let off₀ : F.Opens := ⟨(J₀.support : Set ↥F)ᶜ, J₀.support.isClosed.isOpen_compl⟩
    obtain ⟨hW,_hCoverF,_hInter⟩ :=
      actual_original_second_center_own_affines_cover_over_parameter_zero
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
    have hW' : fCut ⁻¹ᵁ W = off₀ := hW
    have hPre : zPhys ∈ fCut ⁻¹ᵁ W := by
      change fCut zPhys ∈ W
      exact hCartPt ▸ hOffX
    have hOff : zPhys ∈ off₀ :=
      (congrArg (fun T : F.Opens => zPhys ∈ T) hW').mp hPre
    let _ : IsIso (L.toFirstZero ∣_ off₀) :=
      actual_original_second_rees_physical_cut_isIso_off_cut_center
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
    obtain ⟨aF,HA,_haF⟩ := actual_original_first_physical_zero_is_base_change_of_prebase_fibre
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E
    have hLocal := actual_original_first_zero_fibre_local_model_cover
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hY coord hKer hEta (aF zPhys)
    have hAg : Spec.map α ≫ Spec.map g = 𝟙 (Spec (CommRingCat.of k)) :=
      (Spec.map_comp g α).symm.trans ((congrArg Spec.map hα).trans (Spec.map_id _))
    exact actual_selected_off_first_local_model_at L.toFirstZero fBase aF
      (pullback.snd Pu (parameterZero (k := k))) (Spec.map g) HA (Spec.map α) hAg off₀ z hOff hLocal
  · obtain ⟨a,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hMarkedX
    let yU : ↥(U a).toScheme := ⟨x,ha⟩
    have hyU : (U a).ι yU = G.toFirst zG := rfl
    obtain ⟨w,_,hw⟩ := Scheme.exists_preimage_of_isPullback (G.chartCartesian a) yU zG hyU
    have hG : zG ∈ Set.range (G.chart a) := ⟨w,hw⟩
    obtain ⟨hOpen,hSm,hRange⟩ := actual_original_second_selected_marked_chart_smooth
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 dir E V hOwn hOther hGraphs α a
    let j := pullback.fst cK (G.chart a)
    have hz : z ∈ Set.range j := by
      change z ∈ Set.range (pullback.fst cK (G.chart a))
      rw [hRange]
      exact hG
    exact Or.inl ⟨_,j,hOpen,hSm,hz⟩

end
end EPI.ActualOriginalSecondSelectedLocalModelCover
