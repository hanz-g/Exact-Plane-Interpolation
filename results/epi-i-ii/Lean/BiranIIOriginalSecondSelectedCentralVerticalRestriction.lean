import BiranIIOriginalSecondSelectedCentralVerticalIntersection
import BiranIINativeClosedLocalRestrictionTransport
import BiranIINativeSelectedComponentLineSections
/-! In the actual named second family, the vertical labelled closed
subscheme is exactly the inverse image of the original E_i along the
original structural arrows, and the same inverse image on the actual
physical zero fibre. This comparison does not claim the local Rees
identification with Bl_q E_i; that has a separate atlas argument. -/
namespace BiranII.OriginalSecondSelectedCentralVerticalRestriction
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
open BiranII.OriginalSecondSelectedCentralVerticalComponent BiranII.NativeClosedSourceIsoIntersection
open BiranII.OriginalFirstPrebaseStrictSurfaceImage

open BiranII.OriginalSecondSelectedCentralVerticalIntersection
open BiranII.NativeClosedLocalRestrictionTransport BiranII.NativeSelectedComponentLineSections
open BiranII.NativeClosedLineDiagram EPI.ActualOpenDualFrame AlgebraicGeometry.Scheme.Modules

def ActualCentralVerticalRestrictionSquare
    (k : Type u) [Field k] {X B : Scheme.{u}}
    (rX : X ⟶ Spec (CommRingCat.of k)) (rB : B ⟶ Spec (CommRingCat.of k))
    (I J : X.IdealSheafData) (K : B.IdealSheafData) (M : X.Modules) (N : B.Modules) : Prop :=
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    ∃ (eSource : Γ(nativePushPullLine J.subschemeι M,⊤) ≃ₗ[k] Γ(N,⊤))
      (eTarget : Γ(nativePushPullLine (I ⊔ J).subschemeι M,⊤) ≃ₗ[k]
        Γ(nativePushPullLine K.subschemeι N,⊤)),
      ∀ s : Γ(nativePushPullLine J.subschemeι M,⊤),
        eTarget ((actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M).app ⊤ s) =
        (nativePushPullLineUnit K.subschemeι N).app ⊤ (eSource s)

theorem actual_original_second_selected_central_vertical_restriction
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
      let Ipre := originalFirstPrebaseStrictSurfaceImageIdeal
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns)
      let Isel := (((Ipre.comap (fCut ≫ c)).comap L.toFirstZero).comap a)
      let IB := Ipre.comap ((gB ≫ JG.subschemeι) ≫ G.toFirst ≫ c)
      let rZ := pullback.snd fZ (Spec.map α)
      ∀ N : G.obj.Modules,
      let Mcentral := (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback L.toTotal).obj N)
      let Mlocal := (Scheme.Modules.pullback gB).obj ((Scheme.Modules.pullback JG.subschemeι).obj N)
      HasNativeCofinalFrames Mcentral →
      ∃ (eB : Bsel ≅ Jsel.subscheme) (eR : IB.subscheme ≅ (Isel ⊔ Jsel).subscheme),
        eB.hom ≫ Jsel.subschemeι ≫ a ≫ L.toTotal = gB ≫ JG.subschemeι ∧
        eB.hom ≫ Jsel.subschemeι ≫ rZ = rB ∧
        IB = Isel.comap (eB.hom ≫ Jsel.subschemeι) ∧
        eR.hom ≫ (Isel ⊔ Jsel).subschemeι = IB.subschemeι ≫ eB.hom ≫ Jsel.subschemeι ∧
        IB.subschemeι ≫ eB.hom =
          eR.hom ≫ Scheme.IdealSheafData.inclusion (show Jsel ≤ Isel ⊔ Jsel from le_sup_right) ∧
        ActualCentralVerticalRestrictionSquare k rZ rB Isel Jsel IB Mcentral Mlocal := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut L c Eabs Jv
    JG bV α vE hvE fE Bsel gB rB fZ Zk a Jsel Ipre Isel IB rZ N Mcentral Mlocal hM
  obtain ⟨eB,eR,hAmbient,hGround,hK,hR,hTri⟩ :=
    actual_original_second_selected_central_vertical_intersection
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i V hOwn hOther α vE hvE
  let eL : (Scheme.Modules.pullback (eB.hom ≫ Jsel.subschemeι)).obj Mcentral ≅ Mlocal :=
    ((pullbackComp eB.hom Jsel.subschemeι).app Mcentral).symm ≪≫
      nativeSelectedComponentPullbackIso eB Jsel.subschemeι a L.toTotal gB JG.subschemeι hAmbient N
  refine ⟨eB,eR,hAmbient,hGround,hK,hR,hTri,?_⟩
  unfold ActualCentralVerticalRestrictionSquare
  intro overZ
  let _ : Zk.Over (Spec (CommRingCat.of k)) := overZ
  exact actual_native_closed_local_restriction_transport k Isel Jsel eB IB eR hTri rB hGround
    Mcentral hM Mlocal eL

end
end BiranII.OriginalSecondSelectedCentralVerticalRestriction
