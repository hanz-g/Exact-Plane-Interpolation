import BiranIIOriginalSecondSelectedAttachingSeam
import BiranIIOriginalFirstPrebaseAttachingProjectiveLine
import BiranIIOriginalSecondCenterAvoidsStrictSurface
import BiranIINativeStandardProjectivePlaneIntegral

namespace BiranII.OriginalSecondSelectedVerticalOffNonempty
open BiranII.OriginalFirstPhysicalVerticalScalarBaseChange
open BiranII.OriginalAbsoluteFirstCenterCover
open BiranII.OriginalFirstPhysicalZeroBaseChange BiranII.OriginalFirstPhysicalZeroVerticalCartesian
open BiranII.OriginalFirstPrebaseExceptionalFibre BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstPrebaseSurfaceZeroSection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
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

open BiranII.OriginalSecondSelectedAttachingSeam
open BiranII.OriginalSecondCenterAvoidsStrictSurface BiranII.OriginalFirstPrebaseAttachingProjectiveLine
open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter BiranII.OriginalFirstPhysicalRosterEntry
open BiranII.OriginalSurfaceAffineLabel BiranII.NativeStandardProjectivePlaneIntegral
open TopologicalSpace

universe w'
variable {Marks : ι → Type w'}
local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (owns := owns))
local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

theorem actual_original_selected_vertical_off_center_nonempty
    [Finite (Σ i, Marks i)] [IsSeparated π] (hProper : IsProper Pu)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (hEtBase : Etale (E.ι ≫ mu t))
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ E) (i : ι)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEta : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) :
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
    let _κ : Ei ⟶ Spec (CommRingCat.of k) := pullback.snd uY (p i)
    let Jv : X'.IdealSheafData := (emb ≫ m₀).ker.comap c
    let Wb : (pullback π (originalParameterProjection k)).Opens :=
      originalAbsoluteFirstCenterOffSupport (π := π) I
    let U : Z.Opens := uY ⁻¹ᵁ ((originalFirstPrebaseSurfaceZeroSection π) ⁻¹ᵁ Wb)
    let Jstr := (U.ι ≫ m₀).ker
    let _Jreal := Jstr.comap (emb ≫ m₀)
    let _Istr := (Jstr.comap c).comap fCut
    ∃ (α : K ⟶ CommRingCat.of k) (vE : Jv.subscheme ⟶ F),
      g ≫ α = 𝟙 (CommRingCat.of k) ∧
      Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r) ∧
      IsOpenImmersion (Spec.map α) ∧ Flat (Spec.map α) ∧ vE ≫ fCut = Jv.subschemeι ∧
      let fE := vE ≫ fBase
      let El : Scheme.{u} := pullback fE (Spec.map α)
      let jSel : El ⟶ X' := pullback.fst fE (Spec.map α) ≫ Jv.subschemeι
      let Jsel : El.IdealSheafData := (Jcenter t r M E).comap jSel
      (Jsel.support.compl : Set ↥El).Nonempty := by
  intro S X₀ pX X' pE C uE J K j g sZero F fBase z₀ fCut Z m₀ c uY Ei emb κ Jv
    Wb U Jstr Jreal Istr
  obtain ⟨α,vE,lE,hα,hpoint,hOpen,hFlat,hvE,rAbs,rPhys,HAbs,HPhys,hTotal,eR,heR,hER⟩ :=
    actual_original_selected_attaching_seam_returns_to_same_prebase
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r E h0 hEtBase hs i
  let Rphys := Istr.comap vE
  let fE := vE ≫ fBase
  let fR := Rphys.subschemeι ≫ fE
  let a : Spec (CommRingCat.of k) ⟶ Spec K := Spec.map α
  let El := pullback fE a
  let Src := pullback fR a
  let src : Src ⟶ Rphys.subscheme := pullback.fst fR a
  let PLine : Scheme.{u} := Proj (MvPolynomial.homogeneousSubmodule
    {x : Option (Fin 2) // x ≠ none} k)
  let _ : IsIntegral PLine := actual_native_labelled_coordinate_line_integral
  obtain ⟨_b,_hb,_eP,_heP,_hK,eLine,_HL⟩ :=
    actual_original_first_prebase_attaching_projective_line
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper i coord hKer hEta
  let eLine' : Jreal.subscheme ≅ PLine := eLine
  let _ : IsIntegral Jreal.subscheme := IsIntegral.of_isIso eLine'.inv
  let y : Jreal.subscheme := Classical.choice inferInstance
  let x : Src := eR.inv y
  let l : Src ⟶ El := pullback.lift (src ≫ Rphys.subschemeι) (pullback.snd fR a)
    ((Category.assoc src Rphys.subschemeι fE).trans (pullback.condition (f := fR) (g := a)))
  let jSel : El ⟶ X' := pullback.fst fE a ≫ Jv.subschemeι
  have hl : l ≫ jSel = src ≫ (Rphys.subschemeι ≫ (vE ≫ fCut)) := by
    change l ≫ (pullback.fst fE a ≫ Jv.subschemeι) = _
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, ← hvE]
  have hI0 : Rphys.subschemeι (src x) ∈ (Rphys.support : Set ↥Jv.subscheme) := by
    rw [← Rphys.range_subschemeι]
    exact ⟨src x, rfl⟩
  have hI1 : fCut (vE (Rphys.subschemeι (src x))) ∈ (Jstr.comap c).support := by
    have h' := hI0
    change Rphys.subschemeι (src x) ∈ (Istr.comap vE).support at h'
    rw [Scheme.IdealSheafData.support_comap] at h'
    change vE (Rphys.subschemeι (src x)) ∈ ((Jstr.comap c).comap fCut).support at h'
    rw [Scheme.IdealSheafData.support_comap] at h'
    exact h'
  have hI2 : jSel (l x) ∈ (Jstr.comap c).support := by
    have hx := congrArg (fun f : Src ⟶ X' => f x) hl
    simp only [Scheme.Hom.comp_apply] at hx
    exact hx.symm ▸ hI1
  have hD : Disjoint ((Jstr.comap c).support : Set ↥X') ((Jcenter t r M E).support : Set ↥X') :=
    actual_original_second_center_support_disjoint_first_strict_surface
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E
  refine ⟨α,vE,hα,hpoint,hOpen,hFlat,hvE,l x,?_⟩
  intro hx
  apply Set.disjoint_left.mp hD hI2
  change (l x) ∈ ((Jcenter t r M E).comap jSel).support at hx
  rw [Scheme.IdealSheafData.support_comap] at hx
  exact hx

end
end BiranII.OriginalSecondSelectedVerticalOffNonempty
