import BiranIIOriginalSecondSelectedVerticalHorizontalMarkedSingleTransport
import BiranIIOriginalSecondSelectedVerticalCover

/-! Integrality of the actual original second vertical scheme after the
original field choice. Use the same old physical atlas, its selected native
marked-open Rees lifts, and the same off-center identity. -/
namespace BiranII.OriginalSecondSelectedVerticalHorizontalAtlas
open BiranII.OriginalSecondPhysicalVerticalMarkedRees BiranII.OriginalSecondPhysicalVerticalOffRees
open BiranII.SecondPhysicalVerticalMarkedRange BiranII.OriginalFirstPhysicalSelectedVerticalCover
open BiranII.SecondReesPhysicalCutChartData
open BiranII.OriginalSecondRelativeReesPhysicalCutMarkedChart BiranII.OriginalSecondPhysicalVerticalComponent
open BiranII.OriginalFirstPhysicalSelectedVerticalCutIso BiranII.SecondPhysicalVerticalMarkedReesCore
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalSecondCenterPhysicalZeroSameChartIdeal
open AlgebraicGeometry.Scheme.IdealSheafData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open scoped AlgebraicGeometry TensorProduct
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
open BiranII.OriginalSecondOwnAffineParameterZeroChart
open BiranII.OriginalSecondOwnAffineReesParameterCutGraded
open BiranII.OriginalSecondOwnAffineReesParameterCutProjCartesian
open BiranII.OriginalSecondRelativeReesPhysicalCutMarkedComparison


open BiranII.OriginalSecondPhysicalVerticalReesAtlas
open BiranII.OriginalSecondSelectedVerticalCanonicalRees
open BiranII.SelectedPhysicalVerticalOpenCover
open BiranII.SelectedNativeVerticalIntegralCover

open BiranII.OriginalSecondSelectedVerticalCover BiranII.OriginalSecondSelectedVerticalCanonicalBaseIdeal
open BiranII.NativeHorizontalOpenIdealTwist
open BiranII.MarkedGraphTwoCutPivots
open BiranII.NativeFlatReesCanonicalProjection

open BiranII.NativeSelectedHorizontalMarkedTransport
theorem actual_original_selected_vertical_horizontal_atlas
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] (i : ι)
    [DecidableEq (Σ j, Marks j)]
    (s : Finset (Σ j, Marks j)) (weight : (Σ j, Marks j) → ℕ)
    (dir : (Σ j, Marks j) → Fin 2 → k) :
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
      let fBase : F ⟶ Spec K := pullback.snd pE sZero
      let _L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      let z₀ := parameterZero (k := k)
      let y := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
        (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns)
      let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
      let Jv (b : ι) : X'.IdealSheafData :=
        ((pullback.fst y (p b) ≫ pullback.fst Pu z₀).ker).comap c
      let Vbase : Scheme.{u} := (Jv i).subscheme
      let eV : Vbase ⟶ X' := (Jv i).subschemeι
      let JG := (Jv i).comap G.toFirst
      let bV : JG.subscheme ⟶ Vbase :=
        ((Jv i).comapIso G.toFirst).hom ≫ pullback.snd G.toFirst eV
      let Jcent : Vbase.IdealSheafData := (Jcenter t r M E).comap eV
      let Wv : Vbase.Opens := eV ⁻¹ᵁ W
      let Uv (a : Marks i) : Vbase.Opens := eV ⁻¹ᵁ U ⟨i,a⟩
      let B (a : Marks i) : CommRingCat.{u} := Γ(X', U ⟨i,a⟩)
      let _inc (a : Marks i) : Spec (B a) ⟶ X' :=
        (show IsAffineOpen (U ⟨i,a⟩) from (V ⟨i,a⟩).property).fromSpec
      let cV (a : Marks i) : C ⟶ B a := originalSecondOwnAffineBaseCoeff (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E (V ⟨i,a⟩)
      let J2 (a : Marks i) : Ideal (B a) := originalFirstPhysicalSecondAffineIdeal (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E (V ⟨i,a⟩)
      let JB (a : Marks i) : Ideal (B a) := Ideal.span ({(cV a).hom (uE t)} : Set (B a))
      let B₀ (a : Marks i) : CommRingCat.{u} := CommRingCat.of (B a ⧸ JB a)
      let f (a : Marks i) : B a →+* B₀ a := Ideal.Quotient.mk (JB a)
      let _qB (a : Marks i) : B a ⟶ B₀ a := ConcreteCategory.ofHom (C := CommRingCat)
        (X := B a) (Y := B₀ a) (f a)
      let BAll (a : Σ j, Marks j) : CommRingCat.{u} := Γ(X', U a)
      let JAll (a : Σ j, Marks j) : Ideal (BAll a) :=
        originalFirstPhysicalSecondAffineIdeal (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
      let JH : G.obj.IdealSheafData := ∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a
      let axis (a : Σ j, Marks j) (k' : Fin 2) : C := uE (algebraMap k R (dir a k'))
      ∀ (_hReg : ∀ (a : Marks i) (n : ℕ), IsLeftRegular
        (Ideal.Quotient.mk (J2 a ^ n) ((cV a).hom (uE t))))
        (_hCut : ∀ a : Σ j, Marks j,
          fCut.ker.comap (V a).val.ι = (Jv a.1).comap (V a).val.ι)
        (_hGraph : ∀ a : Σ j, Marks j, ∃ φ : MvPolynomial (Fin 2) C →+* BAll a,
          JAll a = (RingHom.ker (MvPolynomial.eval (axis a))).map φ)
        (α : K ⟶ CommRingCat.of k) (_hOpen : IsOpenImmersion (Spec.map α))
        (_hFlat : Flat (Spec.map α)) (vE : Vbase ⟶ F) (_hvE : vE ≫ fCut = eV),
      let fE : Vbase ⟶ Spec K := vE ≫ fBase
      let Esel : Scheme.{u} := pullback fE (Spec.map α)
      let Bsel : Scheme.{u} := pullback (bV ≫ fE) (Spec.map α)
      let eSel : Esel ⟶ Vbase := pullback.fst fE (Spec.map α)
      let gB : Bsel ⟶ JG.subscheme := pullback.fst (bV ≫ fE) (Spec.map α)
      let Dsel : Esel.IdealSheafData := Jcent.comap eSel
      let WS : Esel.Opens := eSel ⁻¹ᵁ Wv
      let _ : Algebra K k := α.hom.toAlgebra
      let gh (a : Marks i) : JC.map (cV a).hom = JB a := by
        change (Ideal.span ({uE t} : Set C)).map (cV a).hom = _
        rw [Ideal.map_span, Set.image_singleton]
      let g (a : Marks i) : K ⟶ B₀ a := ConcreteCategory.ofHom (C := CommRingCat) (X := K) (Y := B₀ a)
        (Ideal.quotientMap (JB a) (cV a).hom (Ideal.map_le_iff_le_comap.mp (gh a).le))
      let T (a : Marks i) : CommRingCat.{u} :=
        let _ : Algebra K (B₀ a) := (g a).hom.toAlgebra
        CommRingCat.of ((B₀ a) ⊗[K] k)
      let J (a : Marks i) : Ideal (T a) :=
        let _ : Algebra K (B₀ a) := (g a).hom.toAlgebra
        ((J2 a).map (f a)).map (algebraMap (B₀ a) ((B₀ a) ⊗[K] k))
      ∃ (bSel : Bsel ⟶ Esel) (offSel : WS.toScheme ⟶ Bsel),
        IsPullback gB bSel bV eSel ∧ WS = Dsel.support.compl ∧
        WS ⊔ (⨆ a, eSel ⁻¹ᵁ Uv a) = ⊤ ∧ IsPullback (𝟙 WS.toScheme) offSel WS.ι bSel ∧

        ∀ a : Marks i,
          NativeSelectedHorizontalMarkedChart bSel (T a) (J a) (eSel ⁻¹ᵁ Uv a) Dsel
            ((Scheme.Modules.pullback gB).obj (JH.comap JG.subschemeι).sheaf)
            (if (⟨i,a⟩ : Σ j, Marks j) ∈ s then weight ⟨i,a⟩ else 0)
 := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut fBase L
    z₀ y c Jv Vbase eV JG bV Jcent Wv Uv B inc cV J2 JB B₀ f qB BAll JAll JH axis
    hReg hCut hGraph α hOpen hFlat vE hvE fE Esel Bsel eSel gB Dsel WS algk gh g T J
  obtain ⟨bSel,offSel,HS,hWS,hCover,hOff⟩ :=
    actual_original_selected_vertical_cover_from_same_selected_plane
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i V hOwn hOther hReg hCut α hOpen hFlat vE hvE
  refine ⟨bSel,offSel,HS,hWS,hCover,hOff,?_⟩
  intro a
  let _ : Algebra K k := algk
  let _ : Algebra K (B₀ a) := (g a).hom.toAlgebra
  let a₀ : Σ j, Marks j := ⟨i,a⟩
  obtain ⟨φ,hφ⟩ := hGraph a₀
  exact BiranII.OriginalSecondSelectedVerticalHorizontalMarkedSingleTransport.actual_original_selected_vertical_horizontal_marked_single_transport
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E s weight
    V hOwn hOther a₀ (hReg a) (hCut a₀) α hOpen hFlat vE hvE
    (axis a₀) φ hφ bSel HS
end
end BiranII.OriginalSecondSelectedVerticalHorizontalAtlas
