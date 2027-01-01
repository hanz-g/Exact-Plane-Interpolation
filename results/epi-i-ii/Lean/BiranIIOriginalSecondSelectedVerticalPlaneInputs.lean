import BiranIIOriginalSecondSelectedVerticalOffNonempty
import BiranIIOriginalFirstSelectedVerticalProjectivePlane
import BiranIIOriginalSelectedParameterZeroResidueUnique
import BiranIIOriginalFirstPhysicalVerticalLabel

namespace BiranII.OriginalSecondSelectedVerticalPlaneInputs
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

theorem actual_original_selected_vertical_plane_integral_and_off_center_nonempty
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
    let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let PPlane : Scheme.{u} := Proj GP
    let proj : PPlane ⟶ Spec (CommRingCat.of k) := Proj.toSpecCoeff (R := k) GP
    ∃ (α : K ⟶ CommRingCat.of k) (vE : Jv.subscheme ⟶ F),
      g ≫ α = 𝟙 (CommRingCat.of k) ∧
      Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r) ∧
      IsOpenImmersion (Spec.map α) ∧ Flat (Spec.map α) ∧ vE ≫ fCut = Jv.subschemeι ∧
      let fE := vE ≫ fBase
      let El : Scheme.{u} := pullback fE (Spec.map α)
      let jSel : El ⟶ X' := pullback.fst fE (Spec.map α) ≫ Jv.subschemeι
      let Jsel : El.IdealSheafData := (Jcenter t r M E).comap jSel
      (Jsel.support.compl : Set ↥El).Nonempty ∧ IsIntegral El ∧
        ∃ e : El ≅ PPlane, e.hom ≫ proj = pullback.snd fE (Spec.map α) := by
  intro S X₀ pX X' pE C uE J K j g sZero F fBase z₀ fCut Z m₀ c uY Ei emb κ Jv GP PPlane proj
  obtain ⟨α,vE,hα,hPoint,hOpen,hFlat,hvE,hOff⟩ :=
    actual_original_selected_vertical_off_center_nonempty
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M E h0 hEtBase hs i coord hKer hEta
  obtain ⟨β,vP,_lE,_eP,hβ,hPointβ,hOpenβ,hFlatβ,hvP,_heP,e,_,hProj⟩ :=
    actual_original_selected_vertical_is_the_same_projective_plane
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r E h0 hEtBase hs i coord hKer hEta
  obtain ⟨_α₀,_,hUnique⟩ :=
    actual_original_selected_parameter_zero_residue_unique_if_etale t r E h0 hEtBase hs
  have hEq : β = α := (hUnique β ⟨hβ,hPointβ,hOpenβ,hFlatβ⟩).trans
    (hUnique α ⟨hα,hPoint,hOpen,hFlat⟩).symm
  subst β
  have hc : IsClosedImmersion fCut :=
    (actual_original_first_physical_label_lies_over_zero
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E i).1
  let _ : IsClosedImmersion fCut := hc
  have hL : vP = vE := (cancel_mono fCut).mp (hvP.trans hvE.symm)
  subst vP
  let _ : IsIntegral PPlane := actual_native_standard_projective_plane_integral
  exact ⟨α,vE,hα,hPoint,hOpen,hFlat,hvE,hOff,IsIntegral.of_isIso e.inv,e,hProj⟩

end
end BiranII.OriginalSecondSelectedVerticalPlaneInputs
