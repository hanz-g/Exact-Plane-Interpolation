import BiranIIOriginalSecondPhysicalVerticalComponent
import BiranIISelectedClosedLiftScalarComponent

/-! In the actual named second family, the vertical labelled closed
subscheme is exactly the inverse image of the original E_i along the
original structural arrows, and the same inverse image on the actual
physical zero fibre. This comparison does not claim the local Rees
identification with Bl_q E_i; that has a separate atlas argument. -/
namespace BiranII.OriginalSecondSelectedCentralVerticalComponent
open BiranII.OriginalFirstPhysicalVerticalLabel BiranII.SecondVerticalLabelCore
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
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSecondPhysicalVerticalComponent BiranII.SelectedClosedLiftScalarComponent
theorem actual_original_second_selected_central_vertical_component
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = z₀)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] (i : ι) :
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
      let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
      let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
      let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
      let JC : Ideal C := Ideal.span ({uE t} : Set C)
      let K : CommRingCat.{u} := CommRingCat.of (C ⧸ JC)
      let jC : C ⟶ K :=
        ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk JC)
      let sZero : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
      let F : Scheme.{u} := pullback pE sZero
      let fCut : F ⟶ X' := pullback.fst pE sZero
      let L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
      let Eabs := pullback.fst uY (p i) ≫ pullback.fst Pu z₀
      let Jv : X'.IdealSheafData := Eabs.ker.comap c
      let JG := Jv.comap G.toFirst
      let bV := (Jv.comapIso G.toFirst).hom ≫ pullback.snd G.toFirst Jv.subschemeι
      ∀ (α : K ⟶ CommRingCat.of k) (vE : Jv.subscheme ⟶ F) (_hvE : vE ≫ fCut = Jv.subschemeι),
      let fE : Jv.subscheme ⟶ Spec K := vE ≫ pullback.snd pE sZero
      let Bsel := pullback (bV ≫ fE) (Spec.map α)
      let gB := pullback.fst (bV ≫ fE) (Spec.map α)
      let rB := pullback.snd (bV ≫ fE) (Spec.map α)
      let fZ := L.toFirstZero ≫ pullback.snd pE sZero
      let Zk := pullback fZ (Spec.map α)
      let a : Zk ⟶ L.obj := pullback.fst fZ (Spec.map α)
      let Jsel : Zk.IdealSheafData := (JG.comap L.toTotal).comap a
      ∃ eB : Bsel ≅ Jsel.subscheme,
        eB.hom ≫ Jsel.subschemeι ≫ a ≫ L.toTotal = gB ≫ JG.subschemeι ∧
        eB.hom ≫ Jsel.subschemeι ≫ pullback.snd fZ (Spec.map α) = rB := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut L c Eabs Jv
    JG bV α vE hvE fE Bsel gB rB fZ Zk a Jsel
  have hClosed := actual_original_first_physical_label_lies_over_zero
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t E i
  let _ : IsClosedImmersion fCut := hClosed.1
  let _ : IsClosedImmersion L.toTotal :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) L.cartesian.flip hClosed.1
  obtain ⟨j,hj,eV,hVtotal,hVbase⟩ := actual_original_second_physical_vertical_component
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i V hOwn hOther
  have hV : j = vE := (cancel_mono fCut).mp (hj.trans hvE.symm)
  subst j
  let jV : JG.subscheme ⟶ L.obj := eV.hom ≫ pullback.fst L.toFirstZero vE
  have hTotal : jV ≫ L.toTotal = JG.subschemeι :=
    (Category.assoc _ _ _).trans hVtotal
  have hBase : jV ≫ L.toFirstZero = bV ≫ vE := by
    calc
      _ = eV.hom ≫ (pullback.fst L.toFirstZero vE ≫ L.toFirstZero) :=
        Category.assoc _ _ _
      _ = eV.hom ≫ (pullback.snd L.toFirstZero vE ≫ vE) :=
        congrArg (eV.hom ≫ ·) pullback.condition
      _ = (eV.hom ≫ pullback.snd L.toFirstZero vE) ≫ vE :=
        (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ vE) hVbase
  have hf : jV ≫ fZ = bV ≫ fE := by
    change jV ≫ (L.toFirstZero ≫ pullback.snd pE sZero) =
      bV ≫ (vE ≫ pullback.snd pE sZero)
    rw [← Category.assoc,hBase,Category.assoc]
  have HP : IsPullback gB rB (jV ≫ fZ) (Spec.map α) := by
    rw [hf]
    exact IsPullback.of_hasPullback (bV ≫ fE) (Spec.map α)
  let θ := HP.isoPullback
  obtain ⟨e,_he,hGround,hRead⟩ := actual_selected_closed_lift_scalar_component
    L.toTotal JG jV hTotal fZ (Spec.map α)
  let eB : Bsel ≅ Jsel.subscheme := θ ≪≫ e
  refine ⟨eB,?_,?_⟩
  · calc
      _ = θ.hom ≫ (e.hom ≫ Jsel.subschemeι ≫ a ≫ L.toTotal) := by
        simp only [eB,Iso.trans_hom,Category.assoc]
      _ = θ.hom ≫ (pullback.fst (jV ≫ fZ) (Spec.map α) ≫ JG.subschemeι) :=
        congrArg (θ.hom ≫ ·) hRead
      _ = (θ.hom ≫ pullback.fst (jV ≫ fZ) (Spec.map α)) ≫ JG.subschemeι :=
        (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ JG.subschemeι) HP.isoPullback_hom_fst
  · calc
      _ = θ.hom ≫ (e.hom ≫ Jsel.subschemeι ≫ pullback.snd fZ (Spec.map α)) := by
        simp only [eB,Iso.trans_hom,Category.assoc]
      _ = θ.hom ≫ pullback.snd (jV ≫ fZ) (Spec.map α) := congrArg (θ.hom ≫ ·) hGround
      _ = _ := HP.isoPullback_hom_snd

end
end BiranII.OriginalSecondSelectedCentralVerticalComponent
