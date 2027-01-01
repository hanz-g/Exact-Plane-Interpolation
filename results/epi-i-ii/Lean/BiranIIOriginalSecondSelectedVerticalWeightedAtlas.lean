import BiranIIOriginalSecondSelectedVerticalCanonicalBaseIdeal
import BiranIINativeHorizontalPowerFromBase
import BiranIINativeWeightedSelectedOffCenter
import BiranIINativeSelectedWeightedAtlas
import BiranIIMarkedGraphTwoCutPivots
import BiranIIOriginalSecondSelectedVerticalCover
import BiranIINativeGraphSelectedRegularPair

/-! Integrality of the actual original second vertical scheme after the
original field choice. Use the same old physical atlas, its selected native
marked-open Rees lifts, and the same off-center identity. -/
namespace BiranII.OriginalSecondSelectedVerticalWeightedAtlas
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
open BiranII.OriginalSecondSelectedVerticalMarkedRees
open BiranII.SelectedPhysicalVerticalOpenCover
open BiranII.SelectedNativeVerticalIntegralCover

open BiranII.OriginalSecondSelectedVerticalCover BiranII.OriginalSecondSelectedVerticalCanonicalRees
open BiranII.NativeGraphSelectedRegularPair BiranII.NativeSelectedVerticalStructure
open BiranII.NativeIdealDirectImage
open scoped nonZeroDivisors BigOperators
open BiranII.NativeSelectedWeightedAtlas BiranII.OriginalSecondSelectedVerticalCanonicalBaseIdeal
open BiranII.NativeWeightedSelectedOffCenter BiranII.NativeBaseWeightedIdealTwoCuts
open BiranII.MarkedGraphTwoCutPivots BiranII.OriginalFirstNativeExceptionalIdealSheaf

theorem actual_original_selected_vertical_weighted_atlas
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] (i : ι)
    (dir : (Σ j, Marks j) → Fin 2 → k)
    [DecidableEq (Σ j, Marks j)] (s : Finset (Σ j, Marks j)) (weight : (Σ j, Marks j) → ℕ) :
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
      let Jbase : X'.IdealSheafData := ∏ a ∈ s, ((qE a).ker) ^ weight a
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
      let _Wv : Vbase.Opens := eV ⁻¹ᵁ W
      let _Uv (a : Marks i) : Vbase.Opens := eV ⁻¹ᵁ U ⟨i,a⟩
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
      let axis (a : Marks i) (j : Fin 2) : C := uE (algebraMap k R (dir ⟨i,a⟩ j))
      ∀ (_hReg : ∀ (a : Marks i) (n : ℕ), IsLeftRegular
        (Ideal.Quotient.mk (J2 a ^ n) ((cV a).hom (uE t))))
        (_hCut : ∀ a : Σ j, Marks j,
          fCut.ker.comap (V a).val.ι = (Jv a.1).comap (V a).val.ι)
        (_hGraph : ∀ a : Marks i, ∃ φ : MvPolynomial (Fin 2) C →+* B a,
          J2 a = (RingHom.ker (MvPolynomial.eval (axis a))).map φ ∧
          φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = (cV a).hom ∧ φ.Flat)
        (α : K ⟶ CommRingCat.of k) (_hOpen : IsOpenImmersion (Spec.map α))
        (_hFlat : Flat (Spec.map α)) (vE : Vbase ⟶ F) (_hvE : vE ≫ fCut = eV),
      let fE : Vbase ⟶ Spec K := vE ≫ fBase
      let Esel : Scheme.{u} := pullback fE (Spec.map α)
      let Bsel : Scheme.{u} := pullback (bV ≫ fE) (Spec.map α)
      let eSel : Esel ⟶ Vbase := pullback.fst fE (Spec.map α)
      let gB : Bsel ⟶ JG.subscheme := pullback.fst (bV ≫ fE) (Spec.map α)
      let _Dsel : Esel.IdealSheafData := Jcent.comap eSel
      let _WS : Esel.Opens := eSel ⁻¹ᵁ _Wv
      let Hsel : Bsel.IdealSheafData := (JH.comap JG.subschemeι).comap gB
      let Ksel : Esel.IdealSheafData := (Jbase.comap eV).comap eSel
      ∃ bSel : Bsel ⟶ Esel, IsPullback gB bSel bV eSel ∧
        Nonempty (WeightedAtlas bSel Hsel Ksel (Marks i)) := by
  classical
  intro S X₀ pX X' V U W D qE hOwn hOther G Jbase JH pE C uE JC K jC sZero F fCut fBase L
    z₀ y c Jv Vbase eV JG bV Jcent Wv Uv B inc cV J2 JB B₀ f qB axis
    hReg hCut hGraph α hOpen hFlat vE hvE fE Esel Bsel eSel gB Dsel WS Hsel Ksel
  obtain ⟨bSel,offSel,HS,hWS,hCover,hOff⟩ :=
    actual_original_selected_vertical_cover_from_same_selected_plane
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i V hOwn hOther hReg hCut α hOpen hFlat vE hvE
  let _ : IsOpenImmersion eSel := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (IsPullback.of_hasPullback fE (Spec.map α)).flip hOpen
  have hBV : JG.subschemeι ≫ G.toFirst = bV ≫ eV := by
    rw [← Scheme.IdealSheafData.comapIso_hom_fst (Jv i) G.toFirst]
    exact (Category.assoc _ _ _).trans
      ((congrArg (((Jv i).comapIso G.toFirst).hom ≫ ·)
        (pullback.condition (f := G.toFirst) (g := eV))).trans
        (Category.assoc _ _ _).symm)
  let Q : (Σ j, Marks j) → X'.IdealSheafData := fun j => (qE j).ker
  have hHsel : Hsel = Ksel.comap bSel :=
    actual_native_weighted_total_pullback_two_squares G.toFirst eV JG.subschemeι bV
      eSel gB bSel hBV HS.w Q s weight
  have hD (a : Σ j, Marks j) : Jcenter t r M E ≤ Q a := by
    change (⨅ b, (qE b).ker) ≤ (qE a).ker
    exact iInf_le _ _
  obtain ⟨hOffH,hOffK⟩ := actual_native_weighted_selected_off_center
    (Jcenter t r M E) Q hD s weight eV eSel bSel WS offSel hOff hWS Hsel hHsel
  let _ : Algebra K k := α.hom.toAlgebra
  let gh (a : Marks i) : JC.map (cV a).hom = JB a := by
    change (Ideal.span ({uE t} : Set C)).map (cV a).hom = _
    rw [Ideal.map_span,Set.image_singleton]
  let g (a : Marks i) : K ⟶ B₀ a := ConcreteCategory.ofHom (C := CommRingCat) (X := K) (Y := B₀ a)
    (Ideal.quotientMap (JB a) (cV a).hom (Ideal.map_le_iff_le_comap.mp (gh a).le))
  let T (a : Marks i) : CommRingCat.{u} :=
    let _ : Algebra K (B₀ a) := (g a).hom.toAlgebra
    CommRingCat.of ((B₀ a) ⊗[K] k)
  let J (a : Marks i) : Ideal (T a) :=
    let _ : Algebra K (B₀ a) := (g a).hom.toAlgebra
    ((J2 a).map (f a)).map (algebraMap (B₀ a) ((B₀ a) ⊗[K] k))
  let n (a : Marks i) : ℕ := if (⟨i,a⟩ : Σ j, Marks j) ∈ s then weight ⟨i,a⟩ else 0
  have hAt (a : Marks i) :
    ∃ (j : Spec (T a) ⟶ Esel) (l : Proj (grade (J a)) ⟶ Bsel) (x : Fin 2 → T a),
      IsOpenImmersion j ∧ Set.range j = (eSel ⁻¹ᵁ Uv a : Set ↥Esel) ∧
      IsOpenImmersion l ∧ IsPullback (Proj.toSpecCoeff (grade (J a))) l j bSel ∧
      (∀ j, x j ∈ J a) ∧ Ideal.span (Set.range x) = J a ∧
      Ideal.span ({x 0,x 1} : Set (T a)) = J a ∧
      x 0 ∈ (T a)⁰ ∧ x 1 ∈ (T a)⁰ ∧
      Ideal.Quotient.mk (Ideal.span ({x 0} : Set (T a))) (x 1) ∈
        (T a ⧸ Ideal.span ({x 0} : Set (T a)))⁰ ∧
      Hsel.comap l = firstNativeExceptionalIdealSheaf (J a) ^ n a ∧
      Ksel.comap j = ofIdealTop (((J a)^n a).map (Scheme.ΓSpecIso (T a)).inv.hom) := by
    let _ : Algebra K (B₀ a) := (g a).hom.toAlgebra
    obtain ⟨bNew,jNew,lNew,hB,hRange,hL,hj,hl,_hId,hK⟩ :=
      actual_original_selected_vertical_canonical_base_ideal
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E s weight V hOwn hOther
        ⟨i,a⟩ (hReg a) (hCut ⟨i,a⟩) α hFlat vE hvE
    have hb : bNew = bSel := (cancel_mono eSel).mp (hB.w.symm.trans HS.w)
    have hL' : IsPullback (Proj.toSpecCoeff (grade (J a))) lNew jNew bSel := hb ▸ hL
    have hH : Hsel.comap lNew = firstNativeExceptionalIdealSheaf (J a) ^ n a :=
      BiranII.NativeHorizontalPowerFromBase.actual_native_horizontal_power_from_same_base_chart
        (J a) (n a) bSel Hsel Ksel jNew lNew hL' hHsel hK
    obtain ⟨φ,hφ,hCoeff,hFφ⟩ := hGraph a
    let x (j : Fin 2) : T a := algebraMap (B₀ a) (T a)
      (f a (φ (MvPolynomial.X j - MvPolynomial.C (axis a j))))
    have hFlatα : α.hom.Flat := Flat.SpecMap_iff.mp hFlat
    obtain ⟨hp,h0,h1,h01⟩ := actual_native_graph_selected_regular_pair
      φ hFφ (cV a).hom hCoeff (uE t) (axis a) (J2 a) hφ α.hom hFlatα
    have hPair : Ideal.span ({x 0,x 1} : Set (T a)) = J a := hp
    have hSpan : Ideal.span (Set.range x) = J a :=
      (congrArg Ideal.span (literal_fin_two_range x)).trans hPair
    have hx (j : Fin 2) : x j ∈ J a := hSpan ▸ Ideal.subset_span ⟨j,rfl⟩
    exact ⟨jNew,lNew,x,hj,hRange,hl,hL',hx,hSpan,hPair,h0,h1,h01,hH,hK⟩
  choose j l x hj hr hl hL hx hSpan hJ h0 h1 h01 hH hK using hAt
  have hCov : WS ⊔ (⨆ a, (j a).opensRange) = ⊤ := by
    have he (a : Marks i) : (j a).opensRange = eSel ⁻¹ᵁ Uv a :=
      TopologicalSpace.Opens.ext ((Scheme.Hom.coe_opensRange (j a)).trans (hr a))
    simp_rw [he]
    exact hCover
  exact ⟨bSel,HS,⟨⟨WS,offSel,hOff,hOffH,hOffK,T,J,x,hx,hSpan,hJ,h0,h1,h01,j,hj,l,hl,hL,hCov,n,hH,hK⟩⟩⟩

end
end BiranII.OriginalSecondSelectedVerticalWeightedAtlas
