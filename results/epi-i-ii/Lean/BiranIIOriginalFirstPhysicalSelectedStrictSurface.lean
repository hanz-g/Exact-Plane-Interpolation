import EPINativeClosedSubschemeTransport
import BiranIIOriginalFirstPrebaseStrictSurfaceImage
import BiranIISelectedClosedVerticalScalar
import BiranIIOriginalFirstPhysicalZeroBaseChange
import BiranIIOriginalSelectedParameterZeroResidue

/-! Actual chosen k-fibre of the original physical parameter-zero
family, not an identification of its entire scalar ring K with k. -/
namespace BiranII.OriginalFirstPhysicalSelectedStrictSurface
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

open BiranII.OriginalFirstPhysicalZeroBaseChange BiranII.OriginalSelectedParameterZeroResidue

open BiranII.OriginalFirstPrebaseStrictSurfaceImage BiranII.SelectedClosedVerticalScalar
open BiranII.OriginalFirstCenterRelativeGlued

theorem actual_original_first_physical_selected_strict_surface_iso
    (t : R) (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] :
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
    let fCut := pullback.fst pE sZero
    let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
    let Ipre := originalFirstPrebaseStrictSurfaceImageIdeal
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
    let Istr := (Ipre.comap c).comap fCut
    ∀ (α : K ⟶ CommRingCat.of k), g ≫ α = 𝟙 (CommRingCat.of k) →
      let Ssel := pullback (Istr.subschemeι ≫ fBase) (Spec.map α)
      ∃ (l : Ipre.subscheme ⟶ pullback Pu z₀) (e : Ssel ≅ Ipre.subscheme),
        l ≫ pullback.fst Pu z₀ = Ipre.subschemeι ∧
        e.hom ≫ Ipre.subschemeι =
          pullback.fst (Istr.subschemeι ≫ fBase) (Spec.map α) ≫ Istr.subschemeι ≫ fCut ≫ c ∧
        e.hom ≫ l ≫ pullback.snd Pu z₀ = pullback.snd (Istr.subschemeι ≫ fBase) (Spec.map α) := by
  intro S X₀ pX X' pE C uE J K j g sZero F fBase z₀ fCut c Ipre Istr α hα Ssel
  obtain ⟨a,HA,ha⟩ := actual_original_first_physical_zero_is_base_change_of_prebase_fibre
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t E
  let d := Spec.map α
  have hd : d ≫ Spec.map g = 𝟙 (Spec (CommRingCat.of k)) :=
    (Spec.map_comp g α).symm.trans ((congrArg Spec.map hα).trans (Spec.map_id _))
  let aK := pullback.fst fBase d
  let bK := pullback.snd fBase d
  let u := aK ≫ a
  have HU : IsPullback u bK (pullback.snd Pu z₀) (𝟙 (Spec (CommRingCat.of k))) := by
    rw [← hd]
    exact (IsPullback.of_hasPullback fBase d).paste_horiz HA
  let _ : IsIso u := HU.isIso_fst_of_isIso
  let m₀ := pullback.fst Pu z₀
  let aZ := aK ≫ fCut ≫ c
  have hProj : u ≫ m₀ = aZ := by
    change (aK ≫ a) ≫ pullback.fst Pu z₀ = _
    calc
      _ = aK ≫ (a ≫ m₀) := Category.assoc _ _ _
      _ = aK ≫ ((fCut ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t)) :=
        congrArg (aK ≫ ·) ha
      _ = aZ := by simp only [aZ,c,Category.assoc]
  let _ : IsClosedImmersion m₀ := actual_original_first_prebase_absolute_cut_closed
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  let _ : Mono aZ := hProj ▸ (inferInstance : Mono (u ≫ m₀))
  obtain ⟨l,hl⟩ := actual_original_first_prebase_strict_surface_image_factors_through_cut
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  let j₀ := l ≫ inv u
  have hj₀ : j₀ ≫ aZ = Ipre.subschemeι := by
    rw [← hProj]
    change (l ≫ inv u) ≫ u ≫ m₀ = Ipre.subschemeι
    rw [Category.assoc,IsIso.inv_hom_id_assoc]
    exact hl
  have HI : IsPullback j₀ (𝟙 Ipre.subscheme) aZ Ipre.subschemeι :=
    IsPullback.of_vert_isIso_mono ⟨hj₀.trans (Category.id_comp _).symm⟩
  let Jcut := Istr.comap aK
  have heq : Jcut = Ipre.comap aZ := by
    change (((Ipre.comap c).comap fCut).comap aK) = Ipre.comap (aK ≫ fCut ≫ c)
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
    simp only [Category.assoc]
  let ρ : Jcut.subscheme ≅ (Ipre.comap aZ).subscheme :=
    eqToIso (congrArg (fun K : (pullback fBase d).IdealSheafData => K.subscheme) heq)
  let e₀ : (Ipre.comap aZ).subscheme ≅ Ipre.subscheme := Ipre.comapIso aZ ≪≫ HI.isoPullback.symm
  have he₀' : e₀.hom ≫ j₀ = (Ipre.comap aZ).subschemeι := by
    change ((Ipre.comapIso aZ).hom ≫ HI.isoPullback.inv) ≫ j₀ = _
    rw [Category.assoc,HI.isoPullback_inv_fst]
    exact Ipre.comapIso_hom_fst aZ
  have he₀ : e₀.hom ≫ Ipre.subschemeι = (Ipre.comap aZ).subschemeι ≫ aZ := by
    rw [← hj₀,← Category.assoc,he₀']
  obtain ⟨eCut,heCut,_hOld,hGround⟩ := actual_selected_closed_label_is_scalar_pullback fBase d Istr
  let e : Ssel ≅ Ipre.subscheme := eCut ≪≫ ρ ≪≫ e₀
  have heA : e.hom ≫ Ipre.subschemeι = eCut.hom ≫ Jcut.subschemeι ≫ aZ := by
    calc
      _ = eCut.hom ≫ ρ.hom ≫ e₀.hom ≫ Ipre.subschemeι := by simp only [e,Iso.trans_hom,Category.assoc]
      _ = eCut.hom ≫ ρ.hom ≫ (Ipre.comap aZ).subschemeι ≫ aZ := by rw [he₀]
      _ = _ := by rw [← Category.assoc ρ.hom, EPI.NativeClosedSubschemeTransport.sameIdeal_subschemeι heq]
  have heL : e.hom ≫ l = eCut.hom ≫ Jcut.subschemeι ≫ u := by
    apply (cancel_mono m₀).mp
    rw [Category.assoc,hl,heA,Category.assoc,Category.assoc,hProj]
  refine ⟨l,e,hl,?_,?_⟩
  · rw [heA]
    change eCut.hom ≫ Jcut.subschemeι ≫ aK ≫ fCut ≫ c = _
    calc
      _ = (eCut.hom ≫ Jcut.subschemeι ≫ aK) ≫ fCut ≫ c := by simp only [Category.assoc]
      _ = (pullback.fst (Istr.subschemeι ≫ fBase) d ≫ Istr.subschemeι) ≫ fCut ≫ c :=
        congrArg (fun f => f ≫ fCut ≫ c) heCut
      _ = _ := Category.assoc _ _ _
  · rw [← Category.assoc,heL,Category.assoc,Category.assoc]
    have hU : u ≫ pullback.snd Pu z₀ = bK := HU.w.trans (Category.comp_id _)
    rw [hU]
    exact hGround

end
end BiranII.OriginalFirstPhysicalSelectedStrictSurface
