import BiranIIOriginalFirstPhysicalVerticalProjectivePlane
import BiranIIOriginalSelectedParameterZeroResidueFlat

namespace BiranII.OriginalFirstSelectedVerticalProjectivePlane
open BiranII.OriginalFirstPhysicalVerticalScalarBaseChange BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstPrebaseExceptionalProjectiveIso BiranII.OriginalFirstPrebaseExceptionalProjectiveOverGround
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

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

open BiranII.OriginalFirstPhysicalVerticalProjectivePlane BiranII.OriginalSelectedParameterZeroResidueFlat

theorem actual_original_selected_vertical_is_the_same_projective_plane
    (t : R) (r : R →+* k) (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (hEtBase : Etale (E.ι ≫ mu t))
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ E) (i : ι)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) :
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
    let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let PPlane : Scheme.{u} := Proj GP
    let proj : PPlane ⟶ Spec (CommRingCat.of k) := Proj.toSpecCoeff (R := k) GP
    ∃ (α : K ⟶ CommRingCat.of k) (vE : Jv.subscheme ⟶ F) (lE : Jv.subscheme ⟶ Ei) (eP : Ei ≅ PPlane),
      g ≫ α = 𝟙 (CommRingCat.of k) ∧
      Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r) ∧
      IsOpenImmersion (Spec.map α) ∧ Flat (Spec.map α) ∧
      vE ≫ fCut = Jv.subschemeι ∧ eP.hom ≫ proj = κ ∧
      let fE := vE ≫ fBase
      ∃ e : pullback fE (Spec.map α) ≅ PPlane,
        e.hom = pullback.fst fE (Spec.map α) ≫ (lE ≫ eP.hom) ∧
        e.hom ≫ proj = pullback.snd fE (Spec.map α) := by
  intro S X₀ pX X' pE C uE J K j g sZero F fBase z₀ fCut Z m₀ c uY Ei emb κ Jv GP PPlane proj
  obtain ⟨α,hα,hpoint,hOpen,hFlat⟩ :=
    actual_original_selected_parameter_zero_residue_is_open_if_etale t r E h0 hEtBase hs
  obtain ⟨vE,lE,eP,hvE,heP,HP,_⟩ :=
    actual_original_physical_vertical_is_projective_plane_base_change
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E i coord hKer hEtale
  refine ⟨α,vE,lE,eP,hα,hpoint,hOpen,hFlat,hvE,heP,?_⟩
  let fE := vE ≫ fBase
  let a : Spec (CommRingCat.of k) ⟶ Spec K := Spec.map α
  let l : pullback fE a ⟶ PPlane := pullback.fst fE a ≫ (lE ≫ eP.hom)
  have hComp : a ≫ Spec.map g = 𝟙 (Spec (CommRingCat.of k)) :=
    (Spec.map_comp g α).symm.trans ((congrArg Spec.map hα).trans (Spec.map_id _))
  have HH : IsPullback l (pullback.snd fE a) proj (a ≫ Spec.map g) :=
    (IsPullback.of_hasPullback fE a).paste_horiz HP
  have HH' : IsPullback l (pullback.snd fE a) proj (𝟙 _) := hComp ▸ HH
  let _ : IsIso l := HH'.isIso_fst_of_isIso
  exact ⟨asIso l,rfl,HH'.w.trans (Category.comp_id _)⟩

end
end BiranII.OriginalFirstSelectedVerticalProjectivePlane
