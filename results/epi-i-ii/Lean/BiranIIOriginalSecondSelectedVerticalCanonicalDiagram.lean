import BiranIINativeSelectedTwoCutDiagram
import BiranIINativeReesCutCoefficientProjection
import BiranIISelectedPhysicalVerticalOpenCover
import BiranIIOriginalSecondPhysicalVerticalMarkedRees
import BiranIIOriginalSecondSelectedVerticalMarkCoefficients
import BiranIISelectedNativeReesCanonicalArm
import BiranIISelectedNativeReesArmIdeal
import BiranIISecondPhysicalVerticalMarkedRange

/-! The chosen actual k fibre of the original second marked vertical chart.
The source is the native Proj of the extension of the actual old J₂
after the literal τ quotient B₀ and then the literal selected scalar tensor.
The original mark, both original scheme maps, and the original centre sheaf
are unchanged. -/
namespace BiranII.OriginalSecondSelectedVerticalCanonicalDiagram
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
open BiranII.NativeSelectedTwoCutDiagram BiranII.NativeReesCutCoefficientProjection
open BiranII.OriginalSecondOwnAffineReesParameterCutGraded BiranII.SelectedPhysicalVerticalOpenCover

theorem actual_original_selected_vertical_canonical_cut_diagram
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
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
      let fBase : F ⟶ Spec K := pullback.snd pE sZero
      let _L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      ∀ a : Σ i, Marks i,
        let B : CommRingCat.{u} := Γ(X', U a)
        let inc : Spec B ⟶ X' := (show IsAffineOpen (U a) from (V a).property).fromSpec
        let cV : C ⟶ B := originalSecondOwnAffineBaseCoeff (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t E (V a)
        let J2 : Ideal B := originalFirstPhysicalSecondAffineIdeal (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
        let JB : Ideal B := Ideal.span ({cV.hom (uE t)} : Set B)
        let B₀ : CommRingCat.{u} := CommRingCat.of (B ⧸ JB)
        let f : B →+* B₀ := Ideal.Quotient.mk JB
        let _qB : B ⟶ B₀ := ConcreteCategory.ofHom (C := CommRingCat) (X := B) (Y := B₀) f
        let _Gr : grade J2 →+*ᵍ grade (J2.map f) :=
          actualOriginalSecondOwnAffineReesParameterCutGraded (π := π)
            (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
            (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
        let P := Proj (grade J2)
        let P₀ := Proj (grade (J2.map f))
        let _proj : P ⟶ Spec B := Proj.toSpecCoeff (R := B) (grade J2)
        let _proj₀ : P₀ ⟶ Spec B₀ := Proj.toSpecCoeff (R := B₀) (grade (J2.map f))
        let j : P ⟶ G.obj := G.chart a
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
          (α : K ⟶ CommRingCat.of k) (_hFlat : Flat (Spec.map α))
          (vE : Jv.subscheme ⟶ F) (_hV : vE ≫ fCut = Jv.subschemeι),
        let fE : Jv.subscheme ⟶ Spec K := vE ≫ fBase
        let _ : Algebra K k := α.hom.toAlgebra
        let _ : Algebra K B₀ := g.hom.toAlgebra
        let T := B₀ ⊗[K] k
        let JT := (J2.map f).map (algebraMap B₀ T)
        let _Pₛ := Proj (grade JT)
        let _qₛ := Spec.map (CommRingCat.ofHom (algebraMap B₀ T))
        let aₛ : Spec (CommRingCat.of k) ⟶ Spec K := Spec.map α
        let Eₛ := pullback fE aₛ
        let Bₛ := pullback (bV ≫ fE) aₛ
        let eₛ : Eₛ ⟶ Jv.subscheme := pullback.fst fE aₛ
        let bₛ : Bₛ ⟶ JG.subscheme := pullback.fst (bV ≫ fE) aₛ
        let Dv : Jv.subscheme.IdealSheafData := (Jcenter t r M E).comap Jv.subschemeι
        Nonempty (CutDiagram f (algebraMap B₀ T) J2 j inc JG.subschemeι bₛ
          Jv.subschemeι eₛ bV (eₛ ⁻¹ᵁ (Jv.subschemeι ⁻¹ᵁ (V a).val)) (Dv.comap eₛ)) := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut fBase L
    a B inc cV J2 JB B₀ f qB Gr P P₀ proj proj₀ j z₀ y c Jv JG bV hJ g
    hReg hCut α hFlat vE hvE fE algk algB T JT Pₛ qₛ aₛ Eₛ Bₛ eₛ bₛ Dv
  obtain ⟨v₀,hv₀,_eB,jCut,hi,jV,ℓ,_hE,hjV,Hcut,hOld,hℓ,HB,hoV,hoℓ⟩ :=
    actual_original_second_physical_vertical_own_marked_rees_chart
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther a hReg hCut
  have hc : IsClosedImmersion fCut :=
    (actual_original_first_physical_label_lies_over_zero
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E a.1).1
  let _ : IsClosedImmersion fCut := hc
  have hLift : v₀ = vE := (cancel_mono fCut).mp (hv₀.trans hvE.symm)
  have hjV' : jV ≫ vE = jCut := hLift ▸ hjV
  have hCoeff : jV ≫ fE = Spec.map g :=
    actual_original_selected_vertical_mark_has_true_parameter_coeff
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E a.1 (V a) vE jV jCut hjV' Hcut
  let _ : Module.Flat K k := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hFlat)
  obtain ⟨bSel,jSel,ℓSel,HBsel,HJsel,Hlocal,HFsel,HChart,hoJsel,hoLsel⟩ :=
    actual_selected_scalar_canonical_rees_on_physical_arm (K := K) (k := k) bV fE (J2.map f)
      jV hoV ℓ hoℓ HB hCoeff
  let DD : X'.IdealSheafData := Jcenter t r M E
  have hDv : (DD.comap fCut).comap v₀ = Dv :=
    (Scheme.IdealSheafData.comap_comp DD v₀ fCut).symm.trans
      (congrArg (DD.comap ·) hv₀)
  have hI₀ : Dv.comap jV = ofIdealTop ((J2.map f).map (Scheme.ΓSpecIso B₀).inv.hom) :=
    (congrArg (fun I' : Jv.subscheme.IdealSheafData => I'.comap jV) hDv.symm).trans hOld
  let qRing : B₀ ⟶ CommRingCat.of T := CommRingCat.ofHom (algebraMap B₀ T)
  have hIₛ : (Dv.comap eₛ).comap jSel = ofIdealTop (JT.map (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom) :=
    actual_selected_arm_center_is_original_ideal_extension Dv (J2.map f) qRing jV eₛ jSel HJsel hI₀
  have hRange : Set.range jV = (Jv.subschemeι ⁻¹ᵁ (V a).val : Set ↥Jv.subscheme) :=
    physical_vertical_marked_range_is_precise_inherited_open (V a) fCut vE Jv.subschemeι
      (Spec.map qB) jCut jV hvE hjV' Hcut
  have hR : Set.range jSel = (eₛ ⁻¹ᵁ (Jv.subschemeι ⁻¹ᵁ (V a).val) : Set ↥Eₛ) :=
    actual_selected_vertical_marked_open_range eₛ (Jv.subschemeι ⁻¹ᵁ (V a).val) jV hRange jSel qₛ HJsel
  have hJV : jV ≫ Jv.subschemeι = Spec.map qB ≫ inc := by
    calc
      jV ≫ Jv.subschemeι = jV ≫ vE ≫ fCut :=
        congrArg (fun l => jV ≫ l) hvE.symm
      _ = jCut ≫ fCut := by rw [← Category.assoc,hjV']
      _ = Spec.map qB ≫ inc := Hcut.w
  have hBase : qₛ ≫ jV = jSel ≫ eₛ := HJsel.w
  have hRead : jSel ≫ eₛ ≫ Jv.subschemeι = qₛ ≫ Spec.map qB ≫ inc :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun l : Spec (CommRingCat.of T) ⟶ Jv.subscheme => l ≫ Jv.subschemeι)
        hBase.symm).trans ((Category.assoc _ _ _).trans (congrArg (qₛ ≫ ·) hJV)))
  let g₀ : P₀ ⟶ P := Proj.map Gr hi
  let g₁ : Pₛ ⟶ P₀ := Proj.map
    (nativeFlatReesScalarGradedMap (S := T) (J2.map f))
    (nativeFlatReesScalarGradedIrrelevant (S := T) (J2.map f))
  have hCoeff (d : B) : Gr.toRingHom (algebraMap B (reesAlgebra J2) d) =
      algebraMap B₀ (reesAlgebra (J2.map f)) (f d) :=
    (actual_original_second_own_affine_rees_cut_coefficients
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)).2 d
  have hC₀ : g₀ ≫ Proj.toSpecCoeff (grade J2) =
      Proj.toSpecCoeff (grade (J2.map f)) ≫ Spec.map qB :=
    native_rees_cut_projection_over_coefficient f J2 Gr hi hCoeff
  exact ⟨⟨bSel,jSel,ℓSel,ℓ,g₀,g₁,HBsel,hR,HChart,hoJsel,hoLsel,hIₛ,hRead,hℓ,HFsel.w.symm,hC₀,Hlocal.w⟩⟩

end
end BiranII.OriginalSecondSelectedVerticalCanonicalDiagram
