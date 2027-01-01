import BiranIIOriginalSecondCutStrictSurfaceIdentity
import BiranIISelectedClosedVerticalScalar

namespace BiranII.OriginalSecondSelectedCentralStrictSurface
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
theorem actual_original_second_selected_central_strict_surface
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
      let fBase := pullback.snd pE sZero
      let I₀ := (originalFirstPrebaseStrictSurfaceImageIdeal
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns)).comap (fCut ≫ c)
      ∀ α : K ⟶ CommRingCat.of k,
      let b := L.toFirstZero
      let fZ := b ≫ fBase
      let Zk := pullback fZ (Spec.map α)
      let a : Zk ⟶ L.obj := pullback.fst fZ (Spec.map α)
      let Ssel := pullback (Istr.subschemeι ≫ fBase) (Spec.map α)
      let _Js := Istr.comap b
      let Isel := (I₀.comap b).comap a
      Istr = I₀ ∧
      ∃ eS : Ssel ≅ Isel.subscheme,
        eS.hom ≫ Isel.subschemeι ≫ a ≫ b =
          pullback.fst (Istr.subschemeι ≫ fBase) (Spec.map α) ≫ Istr.subschemeι ∧
        eS.hom ≫ Isel.subschemeι ≫ pullback.snd fZ (Spec.map α) =
          pullback.snd (Istr.subschemeι ≫ fBase) (Spec.map α) := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut L c Uabs Istr
    fBase I₀ α b fZ Zk a Ssel Js Isel
  have hStrict : Istr = I₀ :=
    (Scheme.IdealSheafData.comap_comp ((Uabs.ι ≫ pullback.fst Pu z₀).ker) fCut c).symm
  have hSel : Js.comap a = Isel :=
    congrArg (fun Q : F.IdealSheafData => (Q.comap b).comap a) hStrict
  obtain ⟨e,he⟩ := actual_original_second_cut_is_iso_over_first_strict_surface
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E V hOwn hOther
  let eI : Istr.subscheme ≅ Js.subscheme := e ≪≫ (Istr.comapIso b).symm
  have hIpre : eI.hom ≫ Js.subschemeι ≫ b = Istr.subschemeι := by
    calc
      _ = e.hom ≫ ((Istr.comapIso b).inv ≫ Js.subschemeι) ≫ b := by
        simp only [eI,Iso.trans_hom,Iso.symm_hom,Category.assoc]
      _ = e.hom ≫ pullback.fst b Istr.subschemeι ≫ b := by
        rw [Scheme.IdealSheafData.comapIso_inv_subschemeι]
      _ = e.hom ≫ pullback.snd b Istr.subschemeι ≫ Istr.subschemeι :=
        congrArg (e.hom ≫ ·) pullback.condition
      _ = _ := by rw [← Category.assoc,he,Category.id_comp]
  have HP : IsPullback (pullback.fst (Istr.subschemeι ≫ fBase) (Spec.map α) ≫ eI.hom)
      (pullback.snd (Istr.subschemeι ≫ fBase) (Spec.map α))
      (Js.subschemeι ≫ fZ) (Spec.map α) := by
    refine (IsPullback.of_hasPullback (Istr.subschemeι ≫ fBase) (Spec.map α)).of_iso
      (Iso.refl _) eI (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.id_comp _).symm
    · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]
    · change (Istr.subschemeι ≫ fBase) ≫ 𝟙 _ = eI.hom ≫ (Js.subschemeι ≫ (b ≫ fBase))
      calc
        _ = Istr.subschemeι ≫ fBase := Category.comp_id _
        _ = (eI.hom ≫ Js.subschemeι ≫ b) ≫ fBase :=
          congrArg (· ≫ fBase) hIpre.symm
        _ = _ := by simp only [Category.assoc]
    · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]
  let θ := HP.isoPullback
  obtain ⟨eS,heS,_hInv,hGround⟩ := actual_selected_closed_label_is_scalar_pullback fZ (Spec.map α) Js
  have hRead : ∃ e' : Ssel ≅ (Js.comap a).subscheme,
      e'.hom ≫ (Js.comap a).subschemeι ≫ a ≫ b =
        pullback.fst (Istr.subschemeι ≫ fBase) (Spec.map α) ≫ Istr.subschemeι ∧
      e'.hom ≫ (Js.comap a).subschemeι ≫ pullback.snd fZ (Spec.map α) =
        pullback.snd (Istr.subschemeι ≫ fBase) (Spec.map α) := by
    let e' := θ ≪≫ eS
    refine ⟨e',?_,?_⟩
    · calc
        _ = θ.hom ≫ ((eS.hom ≫ (Js.comap a).subschemeι ≫ a) ≫ b) := by
          simp only [e',Iso.trans_hom,Category.assoc]
        _ = θ.hom ≫ ((pullback.fst (Js.subschemeι ≫ fZ) (Spec.map α) ≫ Js.subschemeι) ≫ b) :=
          congrArg (fun (g₀ : pullback (Js.subschemeι ≫ fZ) (Spec.map α) ⟶ L.obj) =>
            θ.hom ≫ (g₀ ≫ b)) heS
        _ = (θ.hom ≫ pullback.fst (Js.subschemeι ≫ fZ) (Spec.map α)) ≫ Js.subschemeι ≫ b := by
          simp only [Category.assoc]
        _ = (pullback.fst (Istr.subschemeι ≫ fBase) (Spec.map α) ≫ eI.hom) ≫ Js.subschemeι ≫ b :=
          congrArg (· ≫ Js.subschemeι ≫ b) HP.isoPullback_hom_fst
        _ = _ := by rw [Category.assoc,hIpre]
    · calc
        _ = θ.hom ≫ (eS.hom ≫ (Js.comap a).subschemeι ≫ pullback.snd fZ (Spec.map α)) := by
          simp only [e',Iso.trans_hom,Category.assoc]
        _ = θ.hom ≫ pullback.snd (Js.subschemeι ≫ fZ) (Spec.map α) :=
          congrArg (θ.hom ≫ ·) hGround
        _ = _ := HP.isoPullback_hom_snd
  exact ⟨hStrict,hSel ▸ hRead⟩

end
end BiranII.OriginalSecondSelectedCentralStrictSurface
