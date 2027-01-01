import BiranIIOriginalSecondPhysicalHorizontalWeightedTrace
import BiranIIOriginalSecondPhysicalAttachingSeamScalarBaseChange

/-! The actual physical attaching seam lifts through the true strict surface to the real G, the first-total structural map agrees with the same original prebase R_i arrow, and the whole original horizontal ideal module pulls back to the unit on this seam. -/
namespace BiranII.OriginalSecondPhysicalAttachingSeamLift
open BiranII.OriginalSecondPhysicalHorizontalWeightedTrace
open BiranII.OriginalSecondPhysicalAttachingSeamScalarBaseChange
open BiranII.OriginalSecondPhysicalHorizontalOffSeam BiranII.OffSupportIdealModule
open BiranII.OriginalSecondCutStrictSurfaceIdentity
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

theorem actual_original_physical_attaching_seam_lifts_to_second_family_with_horizontal_unit
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (hProper : IsProper Pu)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = z₀)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ) (i : ι) :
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
      let _L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
      let Uabs : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
      let Istr := (((Uabs.ι ≫ pullback.fst Pu z₀).ker).comap c).comap fCut
      let JH : G.obj.IdealSheafData :=
        ∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a
      let Eabs := pullback.fst uY (p i) ≫ pullback.fst Pu z₀
      let Jreal := ((Uabs.ι ≫ pullback.fst Pu z₀).ker).comap Eabs
      let Jv : X'.IdealSheafData := Eabs.ker.comap c
      ∃ vE : Jv.subscheme ⟶ F,
        vE ≫ fCut = Jv.subschemeι ∧
        let Rphys := Istr.comap vE
        ∃ (rAbs : Rphys.subscheme ⟶ Jreal.subscheme)
          (rPhys : Rphys.subscheme ⟶ Istr.subscheme) (jG : Rphys.subscheme ⟶ G.obj),
          IsPullback Rphys.subschemeι rPhys vE Istr.subschemeι ∧
          jG ≫ G.toFirst = Rphys.subschemeι ≫ Jv.subschemeι ∧
          jG ≫ (G.toFirst ≫ c) = rAbs ≫ (Jreal.subschemeι ≫ Eabs) ∧
          Nonempty ((Scheme.Modules.pullback jG).obj JH.sheaf ≅
            SheafOfModules.unit Rphys.subscheme.ringCatSheaf) := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut L c Uabs Istr JH
    Eabs Jreal Jv
  obtain ⟨vE,_lE,hvE,rAbs,rPhys,_Habs,HP,hTotal,_Hk⟩ :=
    actual_original_physical_attaching_seam_is_scalar_base_change
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E i
  obtain ⟨jStr,hjStr,⟨eH⟩⟩ := actual_original_second_horizontal_weighted_module_unit_on_strict_surface
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E s weight V hOwn hOther
  let Rphys := Istr.comap vE
  let jG : Rphys.subscheme ⟶ G.obj := rPhys ≫ jStr
  have hProj₀ : jG ≫ G.toFirst = Rphys.subschemeι ≫ (vE ≫ fCut) := by
    change (rPhys ≫ jStr) ≫ G.toFirst = _
    rw [Category.assoc, hjStr, ← Category.assoc, ← HP.w, Category.assoc]
  have hProj : jG ≫ G.toFirst = Rphys.subschemeι ≫ Jv.subschemeι :=
    hProj₀.trans (congrArg (Rphys.subschemeι ≫ ·) hvE)
  have hRead : jG ≫ (G.toFirst ≫ c) = rAbs ≫ (Jreal.subschemeι ≫ Eabs) :=
    (Category.assoc jG G.toFirst c).symm.trans
      ((congrArg (· ≫ c) hProj₀).trans
        ((Category.assoc Rphys.subschemeι (vE ≫ fCut) c).trans
          ((congrArg (Rphys.subschemeι ≫ ·) (Category.assoc vE fCut c)).trans
            hTotal.symm)))
  let eUnit : (Scheme.Modules.pullback jG).obj JH.sheaf ≅
      SheafOfModules.unit Rphys.subscheme.ringCatSheaf :=
    ((Scheme.Modules.pullbackComp rPhys jStr).app JH.sheaf).symm ≪≫
      (Scheme.Modules.pullback rPhys).mapIso eH ≪≫
      EPI.ActualPullbackOpenFrame.pullbackUnitIso rPhys
  exact ⟨vE,hvE,rAbs,rPhys,jG,HP,hProj,hRead,⟨eUnit⟩⟩

end
end BiranII.OriginalSecondPhysicalAttachingSeamLift
