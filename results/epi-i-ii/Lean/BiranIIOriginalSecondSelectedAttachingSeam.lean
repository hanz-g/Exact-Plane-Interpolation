import BiranIIOriginalSecondPhysicalAttachingSeamScalarBaseChange
import BiranIIOriginalSelectedParameterZeroResidueFlat

namespace BiranII.OriginalSecondSelectedAttachingSeam
open BiranII.OriginalFirstPhysicalVerticalScalarBaseChange
open BiranII.OriginalAbsoluteFirstCenterCover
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

open BiranII.OriginalSecondPhysicalAttachingSeamScalarBaseChange BiranII.OriginalSelectedParameterZeroResidueFlat

theorem actual_original_selected_attaching_seam_returns_to_same_prebase
    (t : R) (r : R →+* k) (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (hEtBase : Etale (E.ι ≫ mu t))
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ E) (i : ι) :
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
    let Wb : (pullback π (originalParameterProjection k)).Opens :=
      originalAbsoluteFirstCenterOffSupport (π := π) I
    let U : Z.Opens := uY ⁻¹ᵁ ((originalFirstPrebaseSurfaceZeroSection π) ⁻¹ᵁ Wb)
    let Jstr := (U.ι ≫ m₀).ker
    let Jreal := Jstr.comap (emb ≫ m₀)
    let Istr := (Jstr.comap c).comap fCut
    ∃ (α : K ⟶ CommRingCat.of k) (vE : Jv.subscheme ⟶ F) (lE : Jv.subscheme ⟶ Ei),
      g ≫ α = 𝟙 (CommRingCat.of k) ∧
      Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r) ∧
      IsOpenImmersion (Spec.map α) ∧ Flat (Spec.map α) ∧
      vE ≫ fCut = Jv.subschemeι ∧
      let Rphys := Istr.comap vE
      ∃ (rAbs : Rphys.subscheme ⟶ Jreal.subscheme)
        (rPhys : Rphys.subscheme ⟶ Istr.subscheme),
        IsPullback Rphys.subschemeι rAbs lE Jreal.subschemeι ∧
        IsPullback Rphys.subschemeι rPhys vE Istr.subschemeι ∧
        rAbs ≫ (Jreal.subschemeι ≫ (emb ≫ m₀)) =
          Rphys.subschemeι ≫ (vE ≫ (fCut ≫ c)) ∧
        let fR := Rphys.subschemeι ≫ (vE ≫ fBase)
        let fOld := Jreal.subschemeι ≫ κ
        ∃ e : pullback fR (Spec.map α) ≅ Jreal.subscheme,
          e.hom = pullback.fst fR (Spec.map α) ≫ rAbs ∧
          e.hom ≫ fOld = pullback.snd fR (Spec.map α) := by
  intro S X₀ pX X' pE C uE J K j g sZero F fBase z₀ fCut Z m₀ c uY Ei emb κ Jv
    Wb U Jstr Jreal Istr
  obtain ⟨α,hα,hpoint,hOpen,hFlat⟩ :=
    actual_original_selected_parameter_zero_residue_is_open_if_etale t r E h0 hEtBase hs
  obtain ⟨vE,lE,hvE,rAbs,rPhys,HAbs,HPhys,hTotal,HR⟩ :=
    actual_original_physical_attaching_seam_is_scalar_base_change
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E i
  refine ⟨α,vE,lE,hα,hpoint,hOpen,hFlat,hvE,rAbs,rPhys,HAbs,HPhys,hTotal,?_⟩
  let Rphys := Istr.comap vE
  let fR := Rphys.subschemeι ≫ (vE ≫ fBase)
  let fOld := Jreal.subschemeι ≫ κ
  let a : Spec (CommRingCat.of k) ⟶ Spec K := Spec.map α
  let l : pullback fR a ⟶ Jreal.subscheme := pullback.fst fR a ≫ rAbs
  have hComp : a ≫ Spec.map g = 𝟙 (Spec (CommRingCat.of k)) :=
    (Spec.map_comp g α).symm.trans ((congrArg Spec.map hα).trans (Spec.map_id _))
  have HH : IsPullback l (pullback.snd fR a) fOld (a ≫ Spec.map g) :=
    (IsPullback.of_hasPullback fR a).paste_horiz HR
  have HH' : IsPullback l (pullback.snd fR a) fOld (𝟙 _) := hComp ▸ HH
  let _ : IsIso l := HH'.isIso_fst_of_isIso
  exact ⟨asIso l,rfl,HH'.w.trans (Category.comp_id _)⟩

end
end BiranII.OriginalSecondSelectedAttachingSeam
