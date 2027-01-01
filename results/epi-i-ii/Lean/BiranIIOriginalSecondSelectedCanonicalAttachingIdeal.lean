import BiranIIOriginalSecondSelectedVerticalGivenPlane
import BiranIIOriginalFirstSelectedVerticalCanonicalGround
import BiranIIOriginalFirstPrebaseCanonicalHyperplane

namespace BiranII.OriginalSecondSelectedCanonicalAttachingIdeal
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

open BiranII.OriginalSecondSelectedVerticalOffNonempty
open BiranII.OriginalFirstSelectedVerticalProjectivePlane BiranII.OriginalFirstPhysicalVerticalLabel
open BiranII.OriginalSelectedParameterZeroResidueUnique

open BiranII.OriginalSecondSelectedVerticalGivenPlane BiranII.OriginalFirstSelectedVerticalCanonicalGround
open BiranII.OriginalFirstPlaneCoordinateWitness BiranII.OriginalFirstPrebaseCanonicalHyperplane
open BiranII.ProjectiveLabelledHyperplaneMap
open Scheme.IdealSheafData
theorem actual_original_selected_canonical_attaching_ideal
    [Finite (Σ i, Marks i)] [IsSeparated π] (hProper : IsProper Pu)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (i : ι)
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
    let _g : CommRingCat.of k ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
        ((Ideal.Quotient.mk J).comp (uE.comp (algebraMap k R)))
    let sZero : Spec K ⟶ E.toScheme := Spec.map j ≫ E.toScheme.isoSpec.inv
    let F : Scheme.{u} := pullback pE sZero
    let fBase : F ⟶ Spec K := pullback.snd pE sZero
    let z₀ := parameterZero (k := k)
    let _fCut : F ⟶ X' := pullback.fst pE sZero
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
    let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let PPlane : Scheme.{u} := Proj GP
    let _proj : PPlane ⟶ Spec (CommRingCat.of k) := Proj.toSpecCoeff (R := k) GP

    ∀ (α : K ⟶ CommRingCat.of k) (vE : Jv.subscheme ⟶ F),
      let fE := vE ≫ fBase
      let El : Scheme.{u} := pullback fE (Spec.map α)
      let eS : El ⟶ Jv.subscheme := pullback.fst fE (Spec.map α)
      let jSel : El ⟶ X' := eS ≫ Jv.subschemeι
      let Jsel : El.IdealSheafData := (Jcenter t r M E).comap jSel
      let Uabs : Z.Opens := uY ⁻¹ᵁ ((originalFirstPrebaseSurfaceZeroSection π) ⁻¹ᵁ
        originalAbsoluteFirstCenterOffSupport (π := π) I)
      let Ipre := (Uabs.ι ≫ m₀).ker
      ∀ (lE : Jv.subscheme ⟶ Ei) (eP : Ei ≅ PPlane),
        OriginalFirstPlaneCoordinates
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i coord hKer eP →
        (eS ≫ lE) ≫ (emb ≫ m₀) = jSel ≫ c →
        let w := (eS ≫ lE) ≫ eP.hom
        let H := (projectiveLabelledHyperplane (k := k) (none : Option (Fin 2))).ker
        let I_E := Ipre.comap (jSel ≫ c)
        I_E = H.comap w ∧
          Disjoint (I_E.support : Set ↥El) (Jsel.support : Set ↥El)
 := by
  intro S X₀ pX X' pE C uE J K j _g sZero F fBase z₀ fCut Z m₀ c uY Ei emb _κ Jv GP PPlane _proj
    α vE fE El eS jSel Jsel Uabs Ipre lE eP hCanon hAmbient w H I_E
  have hH : Ipre.comap (emb ≫ m₀) = H.comap eP.hom :=
    actual_original_first_prebase_attaching_canonical_hyperplane
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper i coord hKer hEta eP hCanon
  have hEq : I_E = H.comap w := by
    change Ipre.comap (jSel ≫ c) = H.comap ((eS ≫ lE) ≫ eP.hom)
    rw [← hAmbient,comap_comp,hH,← comap_comp]
  have hDisj : Disjoint ((Ipre.comap c).support : Set ↥X')
      ((Jcenter t r M E).support : Set ↥X') :=
    actual_original_second_center_support_disjoint_first_strict_surface
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E
  have hPull : Disjoint (((Ipre.comap c).comap jSel).support : Set ↥El)
      (((Jcenter t r M E).comap jSel).support : Set ↥El) := by
    rw [support_comap (Ipre.comap c) jSel, support_comap (Jcenter t r M E) jSel]
    change Disjoint (jSel ⁻¹' ((Ipre.comap c).support : Set ↥X'))
      (jSel ⁻¹' ((Jcenter t r M E).support : Set ↥X'))
    exact hDisj.preimage jSel
  exact ⟨hEq,by simpa only [← comap_comp, I_E,Jsel] using hPull⟩
end
end BiranII.OriginalSecondSelectedCanonicalAttachingIdeal
