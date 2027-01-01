import BiranIIOriginalFirstPhysicalVerticalLabel
import BiranIIOriginalFirstPrebaseExceptionalPairwiseDisjoint

/-! Foreign original vertical ideal becomes a unit on a selected branch of the actual physical parameter cut. This gives the omission of foreign marked opens in each actual vertical atlas. -/
namespace BiranII.OriginalFirstPhysicalSelectedVerticalForeignUnit
open BiranII.OriginalFirstPhysicalVerticalLabel
open BiranII.OriginalFirstPrebaseExceptionalPairwiseDisjoint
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

theorem actual_original_first_physical_foreign_vertical_ideal_is_unit
    (t : R) (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] (i b : ι) (hbi : b ≠ i) :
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
    let Eᵢ := pullback.fst uY (p i) ≫ m₀
    let Eᵦ := pullback.fst uY (p b) ≫ m₀
    let Jᵢ : X'.IdealSheafData := Eᵢ.ker.comap c
    let Jᵦ : X'.IdealSheafData := Eᵦ.ker.comap c
    ∀ (V : X'.Opens)
      (_hCut : (pullback.fst pE sZero).ker.comap V.ι = Jᵦ.comap V.ι),
      Jᵢ.comap V.ι = ⊤ := by
  intro S X₀ pX X' pE C uE J K j sZero F z₀ uY m₀ c Eᵢ Eᵦ Jᵢ Jᵦ V hCut
  let fCut : F ⟶ X' := pullback.fst pE sZero
  have hJ : fCut.ker ≤ Jᵢ :=
    (actual_original_first_physical_label_lies_over_zero
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E i).2
  have hSep := actual_original_first_prebase_exceptional_supports_disjoint
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i b hbi
  apply (Scheme.IdealSheafData.support_eq_bot_iff (I := Jᵢ.comap V.ι)).mp
  apply le_antisymm ?_ bot_le
  intro z hz
  have hzI : V.ι z ∈ (Jᵢ.support : Set ↥X') := by
    rw [Scheme.IdealSheafData.support_comap] at hz
    exact hz
  have hzF : V.ι z ∈ (fCut.ker.support : Set ↥X') :=
    Scheme.IdealSheafData.support_antitone hJ hzI
  have hzC : z ∈ ((fCut.ker.comap V.ι).support : Set ↥V.toScheme) := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hzF
  have hzB : V.ι z ∈ (Jᵦ.support : Set ↥X') := by
    rw [hCut, Scheme.IdealSheafData.support_comap] at hzC
    exact hzC
  have hi' : c (V.ι z) ∈ Eᵢ.ker.support := by
    change V.ι z ∈ ((Eᵢ.ker.comap c).support : Set ↥X') at hzI
    rw [Scheme.IdealSheafData.support_comap] at hzI
    exact hzI
  have hb' : c (V.ι z) ∈ Eᵦ.ker.support := by
    change V.ι z ∈ ((Eᵦ.ker.comap c).support : Set ↥X') at hzB
    rw [Scheme.IdealSheafData.support_comap] at hzB
    exact hzB
  exact (Set.disjoint_left.mp hSep hi' hb').elim

end
end BiranII.OriginalFirstPhysicalSelectedVerticalForeignUnit
