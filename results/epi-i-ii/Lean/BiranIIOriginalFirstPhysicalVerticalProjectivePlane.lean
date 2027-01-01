import BiranIIOriginalFirstPhysicalVerticalScalarBaseChange
import BiranIIOriginalFirstPrebaseExceptionalProjectiveIso
import BiranIIOriginalFirstPrebaseExceptionalProjectiveOverGround

/-! The actual labelled physical E_i is the base change of its very same canonical P² over k, with the exact structural projection and K quotient. The projective-plane object is not an independently chosen model. -/
namespace BiranII.OriginalFirstPhysicalVerticalProjectivePlane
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

theorem actual_original_physical_vertical_is_projective_plane_base_change
    (t : R) (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] (i : ι)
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
    ∃ (vE : Jv.subscheme ⟶ F) (lE : Jv.subscheme ⟶ Ei) (eP : Ei ≅ PPlane),
      vE ≫ fCut = Jv.subschemeι ∧ eP.hom ≫ proj = κ ∧
      IsPullback (lE ≫ eP.hom) (vE ≫ fBase) proj (Spec.map g) ∧
      ∃ e : Jv.subscheme ≅ pullback proj (Spec.map g),
        e.hom ≫ pullback.fst proj (Spec.map g) = lE ≫ eP.hom ∧
        e.hom ≫ pullback.snd proj (Spec.map g) = vE ≫ fBase := by
  intro S X₀ pX X' pE C uE J K j g sZero F fBase z₀ fCut Z m₀ c uY Ei emb κ Jv GP PPlane proj
  obtain ⟨_,vE,lE,_,_,hvE,_,HL⟩ :=
    actual_original_first_physical_vertical_is_label_scalar_base_change
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E i
  obtain ⟨b,hb,eP,heP⟩ := actual_original_first_prebase_exceptional_projective_iso
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i coord hKer hEtale
  have hp : eP.hom ≫ proj = κ :=
    (congrArg (fun (f : Ei ⟶ PPlane) => f ≫ proj) heP).trans
      (actual_original_first_prebase_exceptional_projective_over_ground
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) i coord hKer b hb)
  have HP : IsPullback (lE ≫ eP.hom) (vE ≫ fBase) proj (Spec.map g) :=
    HL.of_iso (Iso.refl _) eP (Iso.refl _) (Iso.refl _)
      (by change lE ≫ eP.hom = 𝟙 Jv.subscheme ≫ (lE ≫ eP.hom); exact (Category.id_comp _).symm)
      (by change (vE ≫ fBase) ≫ 𝟙 _ = 𝟙 _ ≫ (vE ≫ fBase)
          exact (Category.comp_id _).trans (Category.id_comp _).symm)
      (by change κ ≫ 𝟙 _ = eP.hom ≫ proj; exact (Category.comp_id _).trans hp.symm)
      (by change Spec.map g ≫ 𝟙 _ = 𝟙 _ ≫ Spec.map g
          exact (Category.comp_id _).trans (Category.id_comp _).symm)
  exact ⟨vE,lE,eP,hvE,hp,HP,HP.isoPullback,HP.isoPullback_hom_fst,HP.isoPullback_hom_snd⟩

end
end BiranII.OriginalFirstPhysicalVerticalProjectivePlane
