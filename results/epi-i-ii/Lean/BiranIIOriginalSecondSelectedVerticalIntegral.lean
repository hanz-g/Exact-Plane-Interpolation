import BiranIIOriginalSecondPhysicalVerticalReesAtlas
import BiranIIOriginalSecondSelectedVerticalMarkedRees
import BiranIISelectedPhysicalVerticalOpenCover
import BiranIISelectedNativeVerticalIntegralCover

/-! Integrality of the actual original second vertical scheme after the
original field choice. Use the same old physical atlas, its selected native
marked-open Rees lifts, and the same off-center identity. -/
namespace BiranII.OriginalSecondSelectedVerticalIntegral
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

theorem actual_original_selected_vertical_integral_from_same_selected_plane
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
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
      ∀ (_hReg : ∀ (a : Marks i) (n : ℕ), IsLeftRegular
        (Ideal.Quotient.mk (J2 a ^ n) ((cV a).hom (uE t))))
        (_hCut : ∀ a : Σ j, Marks j,
          fCut.ker.comap (V a).val.ι = (Jv a.1).comap (V a).val.ι)
        (α : K ⟶ CommRingCat.of k) (_hOpen : IsOpenImmersion (Spec.map α))
        (_hFlat : Flat (Spec.map α)) (vE : Vbase ⟶ F) (_hvE : vE ≫ fCut = eV),
      let fE : Vbase ⟶ Spec K := vE ≫ fBase
      let Esel : Scheme.{u} := pullback fE (Spec.map α)
      let Bsel : Scheme.{u} := pullback (bV ≫ fE) (Spec.map α)
      let eSel : Esel ⟶ Vbase := pullback.fst fE (Spec.map α)
      let Dsel : Esel.IdealSheafData := Jcent.comap eSel
      ∀ (_hE : IsIntegral Esel) (_hW : (Dsel.support.compl : Set ↥Esel).Nonempty),
        IsIntegral Bsel := by
  classical
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut fBase L
    z₀ y c Jv Vbase eV JG bV Jcent Wv Uv B inc cV J2 JB B₀ f qB hReg hCut
    α hOpen hFlat vE hvE fE Esel Bsel eSel Dsel hE hW
  let _ : IsIntegral Esel := hE
  let a : Spec (CommRingCat.of k) ⟶ Spec K := Spec.map α
  let gB : Bsel ⟶ JG.subscheme := pullback.fst (bV ≫ fE) a
  have HE := IsPullback.of_hasPullback fE a
  have HB := IsPullback.of_hasPullback (bV ≫ fE) a
  let bSel : Bsel ⟶ Esel :=
    HE.lift (gB ≫ bV) (pullback.snd (bV ≫ fE) a) (by rw [Category.assoc, HB.w])
  have HS : IsPullback gB bSel bV eSel := HB.of_bot' HE
  let _ : IsOpenImmersion eSel :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) HE.flip hOpen
  obtain ⟨_jCut,_jV,_hi,_ℓ,off,oldAtlas,_HSub,_hJ,_hL,hWv,hCov,_hDiff⟩ :=
    actual_original_second_physical_vertical_intrinsic_rees_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i V hOwn hOther hReg hCut
  let WS : Esel.Opens := eSel ⁻¹ᵁ Wv
  have hWV : Wv = Jcent.support.compl := hWv
  have hWS : WS = Dsel.support.compl := by
    calc
      WS = eSel ⁻¹ᵁ Jcent.support.compl :=
        congrArg (fun O : Vbase.Opens => eSel ⁻¹ᵁ O) hWV
      _ = Dsel.support.compl := by
        ext x
        change eSel x ∉ Jcent.support ↔ x ∉ (Jcent.comap eSel).support
        have he : (eSel x ∉ Jcent.support) = (x ∉ (Jcent.comap eSel).support) :=
          congrArg (fun Z : TopologicalSpace.Closeds Esel => x ∉ Z)
            (Scheme.IdealSheafData.support_comap Jcent eSel).symm
        exact ⟨Eq.mp he, Eq.mpr he⟩
  have hNe : Nonempty ↥WS.toScheme := by
    obtain ⟨x,hx⟩ := hW
    have hx' : x ∈ WS := hWS.symm ▸ hx
    exact ⟨⟨x,hx'⟩⟩
  have hCover : WS ⊔ (⨆ j, eSel ⁻¹ᵁ Uv j) = ⊤ :=
    actual_selected_vertical_base_cover eSel Wv Uv hCov
  obtain ⟨offSel,_hoBase,HOsel,_hoSel⟩ :=
    actual_selected_vertical_off_arm bV bSel gB eSel HS Wv off oldAtlas.offCartesian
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
  have hChart (a : Marks i) :
      ∃ (j : Spec (T a) ⟶ Esel) (ℓ : Proj (grade (J a)) ⟶ Bsel),
        IsOpenImmersion j ∧ Set.range j = (eSel ⁻¹ᵁ Uv a : Set ↥Esel) ∧
        IsPullback (Proj.toSpecCoeff (grade (J a))) ℓ j bSel ∧
        Dsel.comap j = ofIdealTop ((J a).map (Scheme.ΓSpecIso (T a)).inv.hom) := by
    let _ : Algebra K (B₀ a) := (g a).hom.toAlgebra
    obtain ⟨_jC,jOld,_ℓOld,_hi,_hjOld,_HjOld,hr,_hOld,bNew,jNew,lNew,_fNew,
      hB,hJ,_hF,hL,hj,_hl,hId⟩ :=
      actual_original_selected_vertical_own_marked_rees_chart
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
        ⟨i,a⟩ (hReg a) (hCut ⟨i,a⟩) α hFlat vE hvE
    have hb : bNew = bSel := (cancel_mono eSel).mp (hB.w.symm.trans HS.w)
    have hrange : Set.range jNew = (eSel ⁻¹ᵁ Uv a : Set ↥Esel) :=
      actual_selected_vertical_marked_open_range eSel (Uv a) jOld hr jNew _ hJ
    exact ⟨jNew,lNew,hj,hrange,hb ▸ hL,hId⟩
  choose jChart lChart hoChart hrChart hCart hID using hChart
  exact actual_selected_vertical_is_integral_by_its_native_rees_cover bSel Dsel
    (fun a => eSel ⁻¹ᵁ Uv a) WS hWS hNe hCover T J jChart hoChart hrChart lChart
    offSel hCart HOsel hID

end
end BiranII.OriginalSecondSelectedVerticalIntegral
