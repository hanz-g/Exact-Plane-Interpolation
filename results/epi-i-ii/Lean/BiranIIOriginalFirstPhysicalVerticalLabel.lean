import BiranIIOriginalFirstPhysicalZeroVerticalCartesian
import BiranIIOriginalFirstPrebaseStrictSurfaceImage

/-! The original labelled vertical closed subscheme of actual X′ lies
scheme-theoretically in the actual physical parameter-zero cut F. -/
namespace BiranII.OriginalFirstPhysicalVerticalLabel
open BiranII.OriginalFirstPhysicalZeroVerticalCartesian
open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian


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

theorem actual_original_first_physical_label_lies_over_zero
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
    let sZero : Spec K ⟶ E.toScheme := Spec.map j ≫ E.toScheme.isoSpec.inv
    let _F : Scheme.{u} := pullback pE sZero
    let z₀ := parameterZero (k := k)
    let uY := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
    let m₀ := pullback.fst Pu z₀
    let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
    let Jv : X'.IdealSheafData := ((pullback.fst uY (p i) ≫ m₀).ker).comap c
    IsClosedImmersion (pullback.fst pE sZero) ∧ (pullback.fst pE sZero).ker ≤ Jv := by
  intro S X₀ pX X' pE C uE J K j sZero F z₀ uY m₀ c Jv
  let f : F ⟶ X' := pullback.fst pE sZero
  obtain ⟨a, H, _⟩ := actual_original_first_physical_zero_vertical_cartesian
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t E
  change IsPullback f a c m₀ at H
  let _ : IsClosedImmersion m₀ :=
    actual_original_first_prebase_absolute_cut_closed
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
  have hf : IsClosedImmersion f :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) H.flip (inferInstance : IsClosedImmersion m₀)
  let e := H.isoPullback
  let q := pullback.fst c m₀
  have hq : e.hom ≫ q = f := H.isoPullback_hom_fst
  have hk : f.ker = m₀.ker.comap c := (congrArg Scheme.Hom.ker hq.symm).trans
    ((Scheme.Hom.ker_comp_of_isIso e.hom q).trans
      (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion m₀ c))
  have he : m₀.ker ≤ (pullback.fst uY (p i) ≫ m₀).ker :=
    Scheme.Hom.le_ker_comp (pullback.fst uY (p i)) m₀
  exact ⟨hf, hk.trans_le (Scheme.IdealSheafData.comap_mono c he)⟩

end
end BiranII.OriginalFirstPhysicalVerticalLabel
