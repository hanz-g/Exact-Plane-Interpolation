import BiranIIOriginalSecondSelectedCentralStrictSurface
import BiranIIOriginalFirstPhysicalSelectedStrictSurface

/-! The actual selected strict component of the original second
central fibre is the actual original prebase strict surface, over
the identical old ambient and actual selected k-projection. -/
namespace BiranII.OriginalSecondSelectedStrictSurfacePrebase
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
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSecondCutStrictSurfaceIdentity BiranII.SelectedClosedVerticalScalar
open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalSecondSelectedCentralStrictSurface
open BiranII.OriginalFirstPhysicalSelectedStrictSurface

theorem actual_original_second_selected_strict_surface_prebase
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (hProper : IsProper Pu)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = z₀)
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
      let Uabs : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
      let _Istr := (((Uabs.ι ≫ pullback.fst Pu z₀).ker).comap c).comap fCut
      let fBase := pullback.snd pE sZero
      let Ipre := originalFirstPrebaseStrictSurfaceImageIdeal
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns)
      let I₀ := Ipre.comap (fCut ≫ c)
      let gK : CommRingCat.of k ⟶ K :=
        ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
          ((Ideal.Quotient.mk JC).comp (uE.comp (algebraMap k R)))
      ∀ (α : K ⟶ CommRingCat.of k), gK ≫ α = 𝟙 (CommRingCat.of k) →
      let b := L.toFirstZero
      let fZ := b ≫ fBase
      let Zk := pullback fZ (Spec.map α)
      let a : Zk ⟶ L.obj := pullback.fst fZ (Spec.map α)
      let Isel := (I₀.comap b).comap a
      ∃ (l : Ipre.subscheme ⟶ pullback Pu z₀) (e : Isel.subscheme ≅ Ipre.subscheme),
        l ≫ pullback.fst Pu z₀ = Ipre.subschemeι ∧
        e.hom ≫ Ipre.subschemeι =
          Isel.subschemeι ≫ a ≫ b ≫ fCut ≫ c ∧
        e.hom ≫ l ≫ pullback.snd Pu z₀ = Isel.subschemeι ≫ pullback.snd fZ (Spec.map α) := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut L c Uabs Istr
    fBase Ipre I₀ gK α hα b fZ Zk a Isel
  obtain ⟨_hStrict,eS,hS,hGroundS⟩ := actual_original_second_selected_central_strict_surface
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E V hOwn hOther α
  obtain ⟨l,eF,hl,hF,hGroundF⟩ := actual_original_first_physical_selected_strict_surface_iso
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t E α hα
  let e : Isel.subscheme ≅ Ipre.subscheme := eS.symm ≪≫ eF
  have he : eS.hom ≫ e.hom = eF.hom := by
    change eS.hom ≫ eS.inv ≫ eF.hom = eF.hom
    exact Iso.hom_inv_id_assoc eS eF.hom
  refine ⟨l,e,hl,?_,?_⟩
  · apply (cancel_epi eS.hom).mp
    have hS' : eS.hom ≫ Isel.subschemeι ≫ a ≫ b =
        pullback.fst (Istr.subschemeι ≫ fBase) (Spec.map α) ≫ Istr.subschemeι := hS
    have hF' : eF.hom ≫ Ipre.subschemeι =
        pullback.fst (Istr.subschemeι ≫ fBase) (Spec.map α) ≫ Istr.subschemeι ≫ fCut ≫ c := hF
    have hComp := congrArg
      (fun f : pullback (Istr.subschemeι ≫ fBase) (Spec.map α) ⟶ F => f ≫ fCut ≫ c) hS'
    have hComp' : eS.hom ≫ Isel.subschemeι ≫ a ≫ b ≫ fCut ≫ c =
        pullback.fst (Istr.subschemeι ≫ fBase) (Spec.map α) ≫ Istr.subschemeι ≫ fCut ≫ c := by
      simpa only [Category.assoc] using hComp
    rw [← Category.assoc,he]
    exact hF'.trans hComp'.symm
  · apply (cancel_epi eS.hom).mp
    rw [← Category.assoc,he]
    exact hGroundF.trans hGroundS.symm

end
end BiranII.OriginalSecondSelectedStrictSurfacePrebase
