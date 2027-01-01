import EPINativeClosedSubschemeTransport
import BiranIIOriginalFirstPhysicalZeroVerticalCartesian
import BiranIIOriginalFirstPrebaseExceptionalFibre
import BiranIIOriginalFirstPrebaseStrictSurfaceImage

/-! The same original labelled vertical closed subscheme in actual X′ is the scalar base change of the same labelled absolute exceptional E_i along the genuine original coefficient quotient k→K. Both projections are retained. -/
namespace BiranII.OriginalFirstPhysicalVerticalScalarBaseChange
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

theorem actual_original_first_physical_vertical_is_label_scalar_base_change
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
    ∃ (a : F ⟶ Z) (jV : Jv.subscheme ⟶ F) (lE : Jv.subscheme ⟶ Ei),
      IsPullback a fBase (pullback.snd Pu z₀) (Spec.map g) ∧
      a ≫ m₀ = fCut ≫ c ∧
      jV ≫ fCut = Jv.subschemeι ∧ lE ≫ emb = jV ≫ a ∧
      IsPullback lE (jV ≫ fBase) κ (Spec.map g) := by
  intro S X₀ pX X' pE C uE J K j g sZero F fBase z₀ fCut Z m₀ c uY Ei emb κ Jv
  obtain ⟨a, HK, ha⟩ := actual_original_first_physical_zero_is_base_change_of_prebase_fibre
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t E
  obtain ⟨a', Hvert', _⟩ := actual_original_first_physical_zero_vertical_cartesian
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t E
  change IsPullback fCut a' c m₀ at Hvert'
  let _ : IsClosedImmersion m₀ :=
    BiranII.OriginalFirstPrebaseStrictSurfaceImage.actual_original_first_prebase_absolute_cut_closed
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
  have haa : a' = a := (cancel_mono m₀).mp
    (Hvert'.w.symm.trans ((Category.assoc fCut (pullback.fst pX E.ι) (pullback.fst Pu (mu t))).symm.trans
      ha.symm))
  have Hvert : IsPullback fCut a c m₀ := haa ▸ Hvert'
  let _ : IsClosedImmersion emb :=
    actual_original_first_prebase_exceptional_fibre_closed
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i
  let W := pullback a emb
  let bF : W ⟶ F := pullback.fst a emb
  let bE : W ⟶ Ei := pullback.snd a emb
  let wX : W ⟶ X' := bF ≫ fCut
  have HA : IsPullback bF bE a emb := IsPullback.of_hasPullback a emb
  have HX : IsPullback wX bE c (emb ≫ m₀) := HA.paste_horiz Hvert
  have hground : emb ≫ pullback.snd Pu z₀ = κ := by
    have huY : uY ≫ π = pullback.snd Pu z₀ := by
      change (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v) (hv := hv)
        (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) ≫ π =
        pullback.snd Pu z₀
      unfold originalFirstPrebaseAbsoluteZeroToSurface
      exact (actual_original_first_prebase_surface_zero_section_cartesian π).lift_snd _ _ _
    have heY : emb ≫ uY = κ ≫ p i := pullback.condition
    exact (congrArg (fun b => emb ≫ b) huY.symm).trans
      ((Category.assoc emb uY π).symm.trans
        ((congrArg (fun b => b ≫ π) heY).trans
          ((Category.assoc κ (p i) π).trans
            ((congrArg (fun b => κ ≫ b) (hbase i)).trans (Category.comp_id κ)))))
  change IsPullback a fBase (pullback.snd Pu z₀) (Spec.map g) at HK
  have HB : IsPullback bE (bF ≫ fBase) κ (Spec.map g) := by
    rw [← hground]
    exact HA.flip.paste_vert HK
  let _ : IsClosedImmersion wX :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) HX.flip
      (inferInstance : IsClosedImmersion (emb ≫ m₀))
  let θ := HX.isoPullback
  let w' := pullback.fst c (emb ≫ m₀)
  have hθ : θ.hom ≫ w' = wX := HX.isoPullback_hom_fst
  have hJ : wX.ker = Jv := (congrArg Scheme.Hom.ker hθ.symm).trans
    ((Scheme.Hom.ker_comp_of_isIso θ.hom w').trans
      (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (emb ≫ m₀) c))
  let ρ : wX.ker.subscheme ≅ Jv.subscheme :=
    eqToIso (congrArg (fun L : X'.IdealSheafData => L.subscheme) hJ)
  let eW : W ≅ Jv.subscheme := (asIso wX.toImage) ≪≫ ρ
  have heW : eW.hom ≫ Jv.subschemeι = wX := by
    change (wX.toImage ≫ ρ.hom) ≫ Jv.subschemeι = wX
    rw [Category.assoc, EPI.NativeClosedSubschemeTransport.sameIdeal_subschemeι hJ]
    exact wX.toImage_imageι
  let jV : Jv.subscheme ⟶ F := eW.inv ≫ bF
  let lE : Jv.subscheme ⟶ Ei := eW.inv ≫ bE
  have hjV : jV ≫ fCut = Jv.subschemeι := by
    change (eW.inv ≫ bF) ≫ fCut = Jv.subschemeι
    rw [Category.assoc]
    change eW.inv ≫ wX = Jv.subschemeι
    rw [← heW, Iso.inv_hom_id_assoc]
  have Hbase : IsPullback lE (jV ≫ fBase) κ (Spec.map g) :=
    HB.of_iso' eW.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        change lE = lE ≫ 𝟙 Ei
        exact (Category.comp_id lE).symm)
      (by simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Category.assoc, jV])
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
  have hAbs : a ≫ m₀ = fCut ≫ c :=
    ha.trans (Category.assoc fCut (pullback.fst pX E.ι) (pullback.fst Pu (mu t)))
  have hSide : lE ≫ emb = jV ≫ a :=
    (Category.assoc eW.inv bE emb).trans
      ((congrArg (eW.inv ≫ ·) HA.w.symm).trans (Category.assoc eW.inv bF a).symm)
  exact ⟨a,jV,lE,HK,hAbs,hjV,hSide,Hbase⟩

end
end BiranII.OriginalFirstPhysicalVerticalScalarBaseChange
