import BiranIIOriginalSecondPhysicalVerticalComponent

/-! Over the exact inherited complement of the original second centre, the named B_i is the identity chart over its original vertical base. No foreign label or changed coefficient scheme is introduced. -/
namespace BiranII.OriginalSecondPhysicalVerticalOffRees
open BiranII.OriginalSecondPhysicalVerticalComponent
open BiranII.OriginalFirstPhysicalVerticalLabel BiranII.SecondVerticalLabelCore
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
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

private theorem verticalOffChart
    {F Z Ev : Scheme.{u}} (z : Z ⟶ F) (v : Ev ⟶ F)
    (W : F.Opens) (off : W.toScheme ⟶ Z)
    (Hoff : IsPullback (𝟙 W.toScheme) off W.ι z) :
    let O : Ev.Opens := v ⁻¹ᵁ W
    ∃ s : O.toScheme ⟶ pullback z v,
      s ≫ pullback.fst z v = (v ∣_ W) ≫ off ∧
      IsPullback (𝟙 O.toScheme) s O.ι (pullback.snd z v) := by
  intro O
  let j : O.toScheme ⟶ W.toScheme := v ∣_ W
  have H₀ : IsPullback j O.ι W.ι v := isPullback_morphismRestrict v W
  have HI : IsPullback (𝟙 O.toScheme) j j (𝟙 W.toScheme) :=
    (IsPullback.id_vert j).flip
  have HO : IsPullback (𝟙 O.toScheme) (j ≫ off) (O.ι ≫ v) z := by
    rw [← H₀.w]
    exact HI.paste_vert Hoff
  let s : O.toScheme ⟶ pullback z v := pullback.lift (j ≫ off) O.ι
    (HO.w.symm.trans (Category.id_comp _))
  have hs₁ : s ≫ pullback.fst z v = j ≫ off := pullback.lift_fst _ _ _
  have hs₂ : s ≫ pullback.snd z v = O.ι := pullback.lift_snd _ _ _
  have Hf : IsPullback (𝟙 O.toScheme) (s ≫ pullback.fst z v) (O.ι ≫ v) z :=
    hs₁.symm ▸ HO
  have hh : (𝟙 O.toScheme) ≫ O.ι = s ≫ pullback.snd z v :=
    (Category.id_comp _).trans hs₂.symm
  exact ⟨s,hs₁,Hf.of_bot hh (IsPullback.of_hasPullback z v).flip⟩

theorem actual_original_second_physical_vertical_off_center_chart
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = z₀)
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
      let L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
      let Eabs := pullback.fst uY (p i) ≫ pullback.fst Pu z₀
      let Jv : X'.IdealSheafData := Eabs.ker.comap c
      let JG := Jv.comap G.toFirst
      let bV : JG.subscheme ⟶ Jv.subscheme :=
        (Jv.comapIso G.toFirst).hom ≫ pullback.snd G.toFirst Jv.subschemeι
      let O : F.Opens := fCut ⁻¹ᵁ W
      ∃ vE : Jv.subscheme ⟶ F, vE ≫ fCut = Jv.subschemeι ∧
        ∃ (eB : JG.subscheme ≅ pullback L.toFirstZero vE) (jO : O.toScheme ⟶ L.obj),
          let OV : Jv.subscheme.Opens := vE ⁻¹ᵁ O
          ∃ pO : OV.toScheme ⟶ JG.subscheme,
            eB.hom ≫ (pullback.fst L.toFirstZero vE ≫ L.toTotal) = JG.subschemeι ∧
            pO ≫ JG.subschemeι = (vE ∣_ O) ≫ (jO ≫ L.toTotal) ∧
            IsPullback (𝟙 OV.toScheme) pO OV.ι bV ∧
            IsOpenImmersion pO := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut L c Eabs Jv JG bV O
  obtain ⟨vE,hvE,eB,hπ,hπ₂⟩ := actual_original_second_physical_vertical_component
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i V hOwn hOther
  obtain ⟨jO,_,_,_,Hoff,_⟩ := actual_original_second_rees_off_chart_on_its_physical_cut
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
  obtain ⟨s,hs,HS⟩ := verticalOffChart L.toFirstZero vE O jO Hoff
  let OV : Jv.subscheme.Opens := vE ⁻¹ᵁ O
  let pO : OV.toScheme ⟶ JG.subscheme := s ≫ eB.inv
  have hp : pO ≫ JG.subschemeι = (vE ∣_ O) ≫ (jO ≫ L.toTotal) := by
    change (s ≫ eB.inv) ≫ JG.subschemeι = _
    rw [Category.assoc, ← hπ, Iso.inv_hom_id_assoc, ← Category.assoc, hs, Category.assoc]
  have HB : IsPullback (𝟙 OV.toScheme) pO OV.ι bV :=
    HS.of_iso (Iso.refl _) (Iso.refl _) eB.symm (Iso.refl _)
      (by
        change (𝟙 OV.toScheme) ≫ 𝟙 OV.toScheme = (𝟙 OV.toScheme) ≫ 𝟙 OV.toScheme
        rfl)
      (by simp only [Iso.refl_hom,Category.id_comp,Iso.symm_hom,pO])
      (by
        change OV.ι ≫ 𝟙 Jv.subscheme = (𝟙 OV.toScheme) ≫ OV.ι
        exact (Category.comp_id OV.ι).trans (Category.id_comp OV.ι).symm)
      (by
        change (pullback.snd L.toFirstZero vE) ≫ 𝟙 Jv.subscheme = eB.inv ≫ bV
        have hbV : eB.hom ≫ pullback.snd L.toFirstZero vE = bV := hπ₂
        rw [Category.comp_id, ← hbV, Iso.inv_hom_id_assoc])
  have ho : IsOpenImmersion pO :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) HB (inferInstance : IsOpenImmersion OV.ι)
  exact ⟨vE,hvE,eB,jO,pO,hπ,hp,HB,ho⟩

end
end BiranII.OriginalSecondPhysicalVerticalOffRees
