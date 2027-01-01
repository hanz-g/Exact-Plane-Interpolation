import BiranIIOriginalSecondSelectedVerticalCanonicalBaseIdeal
import BiranIINativeHorizontalPowerFromBase
import BiranIINativeHorizontalOpenIdealTwist
import BiranIIMarkedGraphTwoCutPivots

/-! The chosen actual k fibre of the original second marked vertical chart.
The source is the native Proj of the extension of the actual old J₂
after the literal τ quotient B₀ and then the literal selected scalar tensor.
The original mark, both original scheme maps, and the original centre sheaf
are unchanged. -/
namespace BiranII.OriginalSecondSelectedVerticalHorizontalMarkedChart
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

open BiranII.OriginalSecondPhysicalVerticalMarkedRees
open BiranII.OriginalFirstPhysicalZeroVerticalCartesian BiranII.OriginalFirstPhysicalVerticalLabel
open BiranII.SecondPhysicalVerticalMarkedRange
open BiranII.OriginalSecondSelectedVerticalMarkCoefficients
open BiranII.SelectedNativeReesCanonicalArm BiranII.SelectedNativeReesArmIdeal
open BiranII.NativeFlatReesCanonicalProjection

open BiranII.OriginalSecondSelectedVerticalCanonicalRees BiranII.OriginalSecondHorizontalWeightOnEveryMarkedChart
open BiranII.NativeHorizontalIdealTwoCuts BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.SelectedPhysicalVerticalOpenCover
open scoped BigOperators
open BiranII.OriginalSecondSelectedVerticalCanonicalDiagram BiranII.OriginalSecondBaseWeightedMarkedIdeal
open BiranII.NativeSelectedTwoCutDiagram
open BiranII.NativeBaseWeightedIdealTwoCuts

open BiranII.OriginalSecondSelectedVerticalCanonicalBaseIdeal
open BiranII.NativeHorizontalPowerFromBase BiranII.NativeHorizontalOpenIdealTwist BiranII.MarkedGraphTwoCutPivots
theorem actual_original_selected_vertical_horizontal_marked_chart
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    [DecidableEq (Σ i, Marks i)] (s : Finset (Σ i, Marks i))
    (weight : (Σ i, Marks i) → ℕ) :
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
      let _Jbase : X'.IdealSheafData := ∏ a ∈ s, ((qE a).ker) ^ weight a
      let JH : G.obj.IdealSheafData := ∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a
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
      ∀ a : Σ i, Marks i,
        let B : CommRingCat.{u} := Γ(X', U a)
        let cV : C ⟶ B := originalSecondOwnAffineBaseCoeff (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t E (V a)
        let J2 : Ideal B := originalFirstPhysicalSecondAffineIdeal (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
        let JB : Ideal B := Ideal.span ({cV.hom (uE t)} : Set B)
        let B₀ : CommRingCat.{u} := CommRingCat.of (B ⧸ JB)
        let f : B →+* B₀ := Ideal.Quotient.mk JB
        let z₀ := parameterZero (k := k)
        let y := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
          (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns)
        let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
        let Jv : X'.IdealSheafData :=
          ((pullback.fst y (p a.1) ≫ pullback.fst Pu z₀).ker).comap c
        let JG := Jv.comap G.toFirst
        let bV : JG.subscheme ⟶ Jv.subscheme :=
          (Jv.comapIso G.toFirst).hom ≫ pullback.snd G.toFirst Jv.subschemeι
        let hJ : JC.map cV.hom = JB := by
          change (Ideal.span ({uE t} : Set C)).map cV.hom = _
          rw [Ideal.map_span, Set.image_singleton]
        let g : K ⟶ B₀ := ConcreteCategory.ofHom (C := CommRingCat) (X := K) (Y := B₀)
          (Ideal.quotientMap JB cV.hom (Ideal.map_le_iff_le_comap.mp hJ.le))
        ∀ (_hReg : ∀ n : ℕ, IsLeftRegular (Ideal.Quotient.mk (J2 ^ n) (cV.hom (uE t))))
          (_hCut : fCut.ker.comap (V a).val.ι = Jv.comap (V a).val.ι)
          (α : K ⟶ CommRingCat.of k) (_hOpen : IsOpenImmersion (Spec.map α))
          (_hFlat : Flat (Spec.map α))
          (vE : Jv.subscheme ⟶ F) (_hV : vE ≫ fCut = Jv.subschemeι),
        let fE : Jv.subscheme ⟶ Spec K := vE ≫ fBase
        let _ : Algebra K k := α.hom.toAlgebra
        let _ : Algebra K B₀ := g.hom.toAlgebra
        let T := B₀ ⊗[K] k
        let JT := (J2.map f).map (algebraMap B₀ T)
        let Pₛ := Proj (grade JT)
        let aₛ : Spec (CommRingCat.of k) ⟶ Spec K := Spec.map α
        let Eₛ := pullback fE aₛ
        let Bₛ := pullback (bV ≫ fE) aₛ
        let eₛ : Eₛ ⟶ Jv.subscheme := pullback.fst fE aₛ
        let bₛ : Bₛ ⟶ JG.subscheme := pullback.fst (bV ≫ fE) aₛ
        let Dv : Jv.subscheme.IdealSheafData := (Jcenter t r M E).comap Jv.subschemeι
        ∀ (axis : Fin 2 → C) (φ : MvPolynomial (Fin 2) C →+* B)
          (_hφ : J2 = (RingHom.ker (MvPolynomial.eval axis)).map φ),
        ∃ (bSel : Bₛ ⟶ Eₛ) (jSel : Spec (CommRingCat.of T) ⟶ Eₛ) (ℓSel : Pₛ ⟶ Bₛ)
          (x : Fin 2 → T),
          IsPullback bₛ bSel bV eₛ ∧
          Set.range jSel = (eₛ ⁻¹ᵁ (Jv.subschemeι ⁻¹ᵁ (V a).val) : Set ↥Eₛ) ∧
          IsPullback (Proj.toSpecCoeff (grade JT)) ℓSel jSel bSel ∧
          IsOpenImmersion jSel ∧ IsOpenImmersion ℓSel ∧
          (Dv.comap eₛ).comap jSel = ofIdealTop (JT.map (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom) ∧
          (∀ j, x j ∈ JT) ∧ Ideal.span (Set.range x) = JT ∧
          Ideal.span ({x 0,x 1} : Set T) = JT ∧
          Nonempty ((Scheme.Modules.pullback ℓSel).obj
            ((Scheme.Modules.pullback bₛ).obj (JH.comap JG.subschemeι).sheaf) ≅
            Proj.twistingSheaf (grade JT) ((if a ∈ s then weight a else 0 : ℕ) : ℤ)) := by
  intro S X₀ pX X' V U W D qE hOwn hOther G Jbase JH pE C uE JC K jC sZero F fCut fBase a B cV J2
    JB B₀ f z₀ y c Jv JG bV hJ g
    hReg hCut α hOpen hFlat vE hvE fE algk algB T JT Pₛ aₛ Eₛ Bₛ eₛ bₛ Dv axis φ hφ
  let _ : Algebra K k := algk
  let _ : Algebra K B₀ := algB
  obtain ⟨bSel,jSel,lSel,hB,hRange,hChart,hj,hl,hId,hK⟩ :=
    actual_original_selected_vertical_canonical_base_ideal
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E s weight V hOwn hOther a hReg hCut α hFlat vE hvE
  have hBV : JG.subschemeι ≫ G.toFirst = bV ≫ Jv.subschemeι := by
    rw [← Scheme.IdealSheafData.comapIso_hom_fst Jv G.toFirst]
    exact (Category.assoc _ _ _).trans
      ((congrArg ((Jv.comapIso G.toFirst).hom ≫ ·)
        (pullback.condition (f := G.toFirst) (g := Jv.subschemeι))).trans
        (Category.assoc _ _ _).symm)
  let Hsel := (JH.comap JG.subschemeι).comap bₛ
  let Ksel := (Jbase.comap Jv.subschemeι).comap eₛ
  have hHsel : Hsel = Ksel.comap bSel :=
    BiranII.NativeBaseWeightedIdealTwoCuts.actual_native_weighted_total_pullback_two_squares
      G.toFirst Jv.subschemeι JG.subschemeι bV eₛ bₛ bSel hBV hB.w
        (fun j' : Σ i, Marks i => (qE j').ker) s weight
  let x₀ (i' : Fin 2) : B₀ := f (φ (MvPolynomial.X i' - MvPolynomial.C (axis i')))
  let x (i' : Fin 2) : T := algebraMap B₀ T (x₀ i')
  obtain ⟨_hX₀,hX,hPair⟩ := actual_marked_graph_two_cut_pivots φ axis f (algebraMap B₀ T) J2 hφ
  have hSpan : Ideal.span (Set.range x) = JT := hX
  have hMem (j' : Fin 2) : x j' ∈ JT := by
    rw [← hSpan]
    exact Ideal.subset_span ⟨j',rfl⟩
  let _ : IsOpenImmersion bₛ := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (IsPullback.of_hasPullback (bV ≫ fE) aₛ).flip hOpen
  let _ : IsOpenImmersion lSel := hl
  let n : ℕ := if a ∈ s then weight a else 0
  have hIdeal : Hsel.comap lSel = firstNativeExceptionalIdealSheaf JT ^ n :=
    actual_native_horizontal_power_from_same_base_chart JT n bSel Hsel Ksel jSel lSel hChart hHsel hK
  have eH := actual_native_horizontal_twist_of_open_ideal JT n (JH.comap JG.subschemeι)
    bₛ lSel hIdeal x hMem hSpan
  exact ⟨bSel,jSel,lSel,x,hB,hRange,hChart,hj,hl,hId,hMem,hSpan,hPair,eH⟩

end
end BiranII.OriginalSecondSelectedVerticalHorizontalMarkedChart
