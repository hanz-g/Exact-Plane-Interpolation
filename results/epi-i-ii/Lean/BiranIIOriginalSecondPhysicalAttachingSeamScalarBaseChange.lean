import BiranIIOriginalFirstPhysicalVerticalScalarBaseChange

/-! The same original physical attaching seam is scalar extension of the actual prebase R_i on E_i. The definition on the physical side is the actual intersection with the first strict-surface ideal, with the true two projections into the prebase component and physical strict surface. -/
namespace BiranII.OriginalSecondPhysicalAttachingSeamScalarBaseChange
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

theorem actual_original_physical_attaching_seam_is_scalar_base_change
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
    let Wb : (pullback π (originalParameterProjection k)).Opens :=
      originalAbsoluteFirstCenterOffSupport (π := π) I
    let U : Z.Opens := uY ⁻¹ᵁ ((originalFirstPrebaseSurfaceZeroSection π) ⁻¹ᵁ Wb)
    let Jstr := (U.ι ≫ m₀).ker
    let Jreal := Jstr.comap (emb ≫ m₀)
    let Istr := (Jstr.comap c).comap fCut
    ∃ (vE : Jv.subscheme ⟶ F) (lE : Jv.subscheme ⟶ Ei),
      vE ≫ fCut = Jv.subschemeι ∧
      let Rphys := Istr.comap vE
      ∃ (rAbs : Rphys.subscheme ⟶ Jreal.subscheme)
        (rPhys : Rphys.subscheme ⟶ Istr.subscheme),
        IsPullback Rphys.subschemeι rAbs lE Jreal.subschemeι ∧
        IsPullback Rphys.subschemeι rPhys vE Istr.subschemeι ∧
        rAbs ≫ (Jreal.subschemeι ≫ (emb ≫ m₀)) =
          Rphys.subschemeι ≫ (vE ≫ (fCut ≫ c)) ∧
        IsPullback rAbs (Rphys.subschemeι ≫ (vE ≫ fBase))
          (Jreal.subschemeι ≫ κ) (Spec.map g) := by
  intro S X₀ pX X' pE C uE J K j g sZero F fBase z₀ fCut Z m₀ c uY Ei emb κ Jv
    Wb U Jstr Jreal Istr
  obtain ⟨a,vE,lE,_,ha,hvE,hL,Hlabel⟩ :=
    actual_original_first_physical_vertical_is_label_scalar_base_change
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E i
  let Rphys := Istr.comap vE
  have hArrow : (vE ≫ fCut) ≫ c = lE ≫ (emb ≫ m₀) :=
    (Category.assoc vE fCut c).trans
      ((congrArg (vE ≫ ·) ha.symm).trans
        ((Category.assoc vE a m₀).symm.trans
          ((congrArg (· ≫ m₀) hL.symm).trans (Category.assoc lE emb m₀))))
  have hIdeal : Rphys = Jreal.comap lE := by
    change ((Jstr.comap c).comap fCut).comap vE = (Jstr.comap (emb ≫ m₀)).comap lE
    rw [← Scheme.IdealSheafData.comap_comp (Jstr.comap c) vE fCut,
      ← Scheme.IdealSheafData.comap_comp Jstr (vE ≫ fCut) c, hArrow,
      Scheme.IdealSheafData.comap_comp Jstr lE (emb ≫ m₀)]
  let θ : Rphys.subscheme ≅ (Jreal.comap lE).subscheme :=
    eqToIso (congrArg (fun D : Jv.subscheme.IdealSheafData => D.subscheme) hIdeal)
  let eAbs : Rphys.subscheme ≅ pullback lE Jreal.subschemeι := θ ≪≫ Jreal.comapIso lE
  let rAbs : Rphys.subscheme ⟶ Jreal.subscheme := eAbs.hom ≫ pullback.snd lE Jreal.subschemeι
  have hAbs : eAbs.hom ≫ pullback.fst lE Jreal.subschemeι = Rphys.subschemeι := by
    change (θ.hom ≫ (Jreal.comapIso lE).hom) ≫ pullback.fst lE Jreal.subschemeι = _
    rw [Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst]
    exact EPI.NativeClosedSubschemeTransport.sameIdeal_subschemeι hIdeal
  have HAbs : IsPullback Rphys.subschemeι rAbs lE Jreal.subschemeι :=
    (IsPullback.of_hasPullback lE Jreal.subschemeι).of_iso' eAbs (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (hAbs.trans (Category.comp_id _).symm)
      (show rAbs = rAbs ≫ 𝟙 Jreal.subscheme from (Category.comp_id rAbs).symm)
      (by simp only [Iso.refl_hom,Category.id_comp,Category.comp_id])
      (by simp only [Iso.refl_hom,Category.id_comp,Category.comp_id])
  let ePhys := Istr.comapIso vE
  let rPhys : Rphys.subscheme ⟶ Istr.subscheme := ePhys.hom ≫ pullback.snd vE Istr.subschemeι
  have hPhys : ePhys.hom ≫ pullback.fst vE Istr.subschemeι = Rphys.subschemeι :=
    Scheme.IdealSheafData.comapIso_hom_fst Istr vE
  have HPhys : IsPullback Rphys.subschemeι rPhys vE Istr.subschemeι :=
    (IsPullback.of_hasPullback vE Istr.subschemeι).of_iso' ePhys (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (hPhys.trans (Category.comp_id _).symm)
      (show rPhys = rPhys ≫ 𝟙 Istr.subscheme from (Category.comp_id rPhys).symm)
      (by simp only [Iso.refl_hom,Category.id_comp,Category.comp_id])
      (by simp only [Iso.refl_hom,Category.id_comp,Category.comp_id])
  have hTotal : rAbs ≫ (Jreal.subschemeι ≫ (emb ≫ m₀)) =
      Rphys.subschemeι ≫ (vE ≫ (fCut ≫ c)) :=
    (Category.assoc rAbs Jreal.subschemeι (emb ≫ m₀)).symm.trans
      ((congrArg (· ≫ (emb ≫ m₀)) HAbs.w.symm).trans
        ((Category.assoc Rphys.subschemeι lE (emb ≫ m₀)).trans
          ((congrArg (Rphys.subschemeι ≫ ·) hArrow.symm).trans
            (congrArg (Rphys.subschemeι ≫ ·) (Category.assoc vE fCut c)))))
  exact ⟨vE,lE,hvE,rAbs,rPhys,HAbs,HPhys,hTotal,HAbs.flip.paste_vert Hlabel⟩

end
end BiranII.OriginalSecondPhysicalAttachingSeamScalarBaseChange
