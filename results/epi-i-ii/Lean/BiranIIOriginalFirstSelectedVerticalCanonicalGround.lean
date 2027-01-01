import BiranIIOriginalFirstPhysicalVerticalScalarBaseChange
import BiranIIOriginalFirstPhysicalVerticalLabel

/-! On the actual chosen scalar cut (not an independently chosen residue
or plane), the canonical map back to the same labelled prebase exceptional
surface is an isomorphism over the chosen ground field. The closed
ambient arrow identifying the chosen label is retained. -/
namespace BiranII.OriginalFirstSelectedVerticalCanonicalGround
open BiranII.OriginalFirstPhysicalZeroBaseChange BiranII.OriginalFirstPhysicalZeroVerticalCartesian
open BiranII.OriginalFirstPrebaseExceptionalFibre BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstPrebaseSurfaceZeroSection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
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


open BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalPrincipalRatioGraph BiranII.OriginalCommonPrincipalParameterZero
open BiranII.OriginalPointedCoordinateGraph

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

open BiranII.OriginalFirstPhysicalVerticalScalarBaseChange BiranII.OriginalFirstPhysicalVerticalLabel
theorem actual_original_first_selected_vertical_canonical_ground
    (t : R) (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] (i : ι) :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
    let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
    let J : Ideal C := Ideal.span ({uE t} : Set C)
    let K : CommRingCat.{u} := CommRingCat.of (C ⧸ J)
    let j : C ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk J)
    let g : CommRingCat.of k ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
        ((Ideal.Quotient.mk J).comp (uE.comp (algebraMap k R)))
    let sZero : Spec K ⟶ E.toScheme := Spec.map j ≫ E.toScheme.isoSpec.inv
    let F : Scheme.{u} := pullback pE sZero
    let fBase : F ⟶ Spec K := pullback.snd pE sZero
    let z₀ := parameterZero (k := k)
    let fCut : F ⟶ X' := pullback.fst pE sZero
    let Z : Scheme.{u} := pullback Pu z₀
    let m₀ : Z ⟶ _ := pullback.fst Pu z₀
    let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
    let uY := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
    let Ei : Scheme.{u} := pullback uY (p i)
    let emb : Ei ⟶ Z := pullback.fst uY (p i)
    let κ : Ei ⟶ Spec (CommRingCat.of k) := pullback.snd uY (p i)
    let Jv : X'.IdealSheafData := (emb ≫ m₀).ker.comap c
    ∀ (α : K ⟶ CommRingCat.of k) (vE : Jv.subscheme ⟶ F),
      g ≫ α = 𝟙 (CommRingCat.of k) → vE ≫ fCut = Jv.subschemeι →
      let fE : Jv.subscheme ⟶ Spec K := vE ≫ fBase
      let Esel : Scheme.{u} := pullback fE (Spec.map α)
      let eSel : Esel ⟶ Jv.subscheme := pullback.fst fE (Spec.map α)
      let rS : Esel ⟶ Spec (CommRingCat.of k) := pullback.snd fE (Spec.map α)
      ∃ lE : Jv.subscheme ⟶ Ei, lE ≫ (emb ≫ m₀) = Jv.subschemeι ≫ c ∧
        IsIso (eSel ≫ lE) ∧ (eSel ≫ lE) ≫ κ = rS := by
  intro S X₀ pX X' pE C uE J K j g sZero F fBase z₀ fCut Z m₀ c uY Ei emb κ Jv
    α vE hα hvE fE Esel eSel rS
  obtain ⟨a,jV,lE,_HK,hAbs,hjV,hSide,Hbase⟩ :=
    actual_original_first_physical_vertical_is_label_scalar_base_change
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E i
  let _ : IsClosedImmersion fCut :=
    (actual_original_first_physical_label_lies_over_zero
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E i).1
  have he : jV = vE := (cancel_mono fCut).mp (hjV.trans hvE.symm)
  have Hbase' : IsPullback lE fE κ (Spec.map g) := by
    change IsPullback lE (vE ≫ fBase) κ (Spec.map g)
    rw [← he]
    exact Hbase
  have hComp : Spec.map α ≫ Spec.map g = 𝟙 (Spec (CommRingCat.of k)) :=
    (Spec.map_comp g α).symm.trans ((congrArg Spec.map hα).trans (Spec.map_id _))
  have Hsel : IsPullback (eSel ≫ lE) rS κ (Spec.map α ≫ Spec.map g) :=
    (IsPullback.of_hasPullback fE (Spec.map α)).paste_horiz Hbase'
  have Hsel' : IsPullback (eSel ≫ lE) rS κ (𝟙 _) := hComp ▸ Hsel
  have hRead : lE ≫ (emb ≫ m₀) = Jv.subschemeι ≫ c := by
    rw [← Category.assoc,hSide,Category.assoc,hAbs,← Category.assoc,hjV]
  exact ⟨lE,hRead,Hsel'.isIso_fst_of_isIso,Hsel'.w.trans (Category.comp_id _)⟩

end
end BiranII.OriginalFirstSelectedVerticalCanonicalGround
