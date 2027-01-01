import BiranIIOriginalFirstStrictSurfacePhysicalOffCenter
import BiranIIOriginalSecondRelativeReesPhysicalCutOffIso

namespace BiranII.OriginalSecondCutStrictSurfaceIdentity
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

/-- The actual second blowup after the physical zero cut is an isomorphism
over the pullback of the original strict surface. The iso's projection
is the identity, so restrictions to its attached lines use the same
original structural arrow. -/
theorem actual_original_second_cut_is_iso_over_first_strict_surface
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
      let Istr := (((Uabs.ι ≫ pullback.fst Pu z₀).ker).comap c).comap fCut
      ∃ e : Istr.subscheme ≅ pullback L.toFirstZero Istr.subschemeι,
        e.hom ≫ pullback.snd L.toFirstZero Istr.subschemeι = 𝟙 (Istr.subscheme) := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut L c Uabs Istr
  let b : L.obj ⟶ F := L.toFirstZero
  let J₀ : F.IdealSheafData := (Jcenter t r M E).comap fCut
  let off₀ : F.Opens := ⟨(J₀.support : Set ↥F)ᶜ, J₀.support.isClosed.isOpen_compl⟩
  let _ : IsIso (b ∣_ off₀) :=
    actual_original_second_rees_physical_cut_isIso_off_cut_center
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
  obtain ⟨j, hj⟩ : ∃ j : Istr.subscheme ⟶ off₀.toScheme,
      j ≫ off₀.ι = Istr.subschemeι :=
    actual_original_first_strict_surface_factors_off_second_cut_center
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E
  let jUp : Istr.subscheme ⟶ (b ⁻¹ᵁ off₀).toScheme := j ≫ inv (b ∣_ off₀)
  have H : IsPullback jUp (𝟙 (Istr.subscheme)) (b ∣_ off₀) j :=
    IsPullback.of_vert_isIso ⟨by simp [jUp]⟩
  have H' : IsPullback (jUp ≫ (b ⁻¹ᵁ off₀).ι) (𝟙 (Istr.subscheme)) b Istr.subschemeι := by
    simpa only [hj] using H.paste_horiz (isPullback_morphismRestrict b off₀).flip
  exact ⟨H'.isoPullback, H'.isoPullback_hom_snd⟩

end
end BiranII.OriginalSecondCutStrictSurfaceIdentity
