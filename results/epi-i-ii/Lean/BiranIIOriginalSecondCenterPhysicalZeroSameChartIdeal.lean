import BiranIIOriginalSecondCenterPhysicalZeroAffineIdeal

/-! The same actual closed chart from the global atlas carries the literal
cut-center kernel. The formula follows from the two identical composites
to the physical total; no new affine chart is selected for the conclusion. -/
namespace BiranII.OriginalSecondCenterPhysicalZeroSameChartIdeal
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





open BiranII.OriginalPrincipalRatioGraph BiranII.SurjectiveKernelSquare
open BiranII.OriginalFirstPhysicalSecondOwnMarkSplit

open BiranII.OriginalSecondOwnAffineParameterZeroChart
open BiranII.OriginalFirstPhysicalSecondAffineRees
open BiranII.SecondClosedFiberAffineIdealReadback
open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open Scheme.IdealSheafData

local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSecondCenterPhysicalZeroAffineIdeal

theorem actual_original_second_center_physical_zero_same_chart_ideal
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
    let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
    let JC : Ideal C := Ideal.span ({uE t} : Set C)
    let K : CommRingCat.{u} := CommRingCat.of (C ⧸ JC)
    let jC : C ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk JC)
    let fBase : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
    let F : Scheme.{u} := pullback pE fBase
    let cut : F ⟶ X' := pullback.fst pE fBase
    let J₂ : X'.IdealSheafData := Jcenter t r M E
    ∀ V : X'.affineOpens,
      let B : CommRingCat.{u} := Γ(X', V.val)
      let incV : Spec B ⟶ X' := (show IsAffineOpen V.val from V.property).fromSpec
      let cV : C ⟶ B := originalSecondOwnAffineBaseCoeff (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E V
      let JB : Ideal B := Ideal.span ({cV.hom (uE t)} : Set B)
      let B₀ : CommRingCat.{u} := CommRingCat.of (B ⧸ JB)
      let jB : B ⟶ B₀ :=
        ConcreteCategory.ofHom (C := CommRingCat) (X := B) (Y := B₀) (Ideal.Quotient.mk JB)
      let K₂ : Ideal B := originalFirstPhysicalSecondAffineIdeal
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      ∀ (jCut : Spec B₀ ⟶ F)
        (_H : IsPullback jCut (Spec.map jB) cut incV),
        (J₂.comap cut).comap jCut =
          ofIdealTop ((K₂.map jB.hom).map (Scheme.ΓSpecIso B₀).inv.hom) := by
  intro S X₀ pX X' pE C uE JC K jC fBase F cut J₂ V B incV cV JB B₀ jB K₂ jCut H
  obtain ⟨j, H₀, _hOpen, hJ⟩ := actual_original_second_center_physical_zero_affine_ideal
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M E V
  have h₁ : jCut ≫ cut = Spec.map jB ≫ incV := H.w
  have h₂ : j ≫ cut = Spec.map jB ≫ incV := H₀.w
  calc
    (J₂.comap cut).comap jCut = J₂.comap (jCut ≫ cut) :=
      (Scheme.IdealSheafData.comap_comp J₂ jCut cut).symm
    _ = J₂.comap (j ≫ cut) := congrArg (J₂.comap ·) (h₁.trans h₂.symm)
    _ = (J₂.comap cut).comap j := Scheme.IdealSheafData.comap_comp J₂ j cut
    _ = _ := hJ

end
end BiranII.OriginalSecondCenterPhysicalZeroSameChartIdeal
