import BiranIIOriginalFirstPhysicalSecondAffineSeam

/-! Read existence and uniqueness over the same ordinary overlap from the
already verified Cartesian square for the actual canonical seam. -/
namespace BiranII.OriginalFirstPhysicalSecondAffineSeamUniqueLift
open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstReesGraphTauLift reesAlgebra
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


variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

open BiranII.OriginalFirstGluedGraphArrow

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)



open BiranII.OriginalGluedSelectedZeroFiberMark BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalRosterSurfaceReadback
open BiranII.OriginalFirstPhysicalSigmaRoster BiranII.ClosedSectionRosterGoodOpen
open BiranII.OriginalFirstRelativeSelectedRatioDiscrimination
open BiranII.OriginalFirstGluedRelativeSectionClosed
open BiranII.OriginalFirstTypedMarkedRelativeSection BiranII.OriginalFirstTypedMarkedRelativeGraphComparison


local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "f" t:arg => (pullback.snd Pu (mu t))

local notation "Z" t:arg D:arg => (pullback (f t) (Scheme.Opens.ι D))
local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPhysicalSecondAffineRees BiranII.OriginalAbsoluteFirstCenterOffSupportProj

open BiranII.OriginalFirstPhysicalSecondAffineOffSupport
open BiranII.OriginalFirstPhysicalSecondCenterTauCover

local notation "off₂" => (originalFirstPhysicalSecondCenterOffSupport
  (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "b₂" => (originalFirstPhysicalSecondAffineProjection
  (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPhysicalSecondAffineSeamProjectionEquality
open BiranII.OriginalFirstPhysicalSecondAffineSeamProjectionRestriction
open BiranII.OpenChartOffSupportSeam

theorem unique_lift_over_open_of_identity_square
    {U P X : Scheme.{u}} {a : U ⟶ P} {«f» : P ⟶ X} {j : U ⟶ X}
    (H : IsPullback a (𝟙 U) «f» j) (b : U ⟶ P) (hb : b ≫ «f» = j) : b = a := by
  have hcomm : b ≫ «f» = (𝟙 U) ≫ j := hb.trans (Category.id_comp j).symm
  let g : U ⟶ U := H.lift b (𝟙 U) hcomm
  have h₁ : g ≫ a = b := H.lift_fst b (𝟙 U) hcomm
  have h₂ : g ≫ 𝟙 U = 𝟙 U := H.lift_snd b (𝟙 U) hcomm
  have hg : g = 𝟙 U := (Category.comp_id g).symm.trans h₂
  exact h₁.symm.trans ((congrArg (fun k : U ⟶ U => k ≫ a) hg).trans (Category.id_comp a))

theorem actual_original_second_affine_seam_unique_lift
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens) (V : (Z t D).affineOpens) :
    let X : Scheme.{u} := Z t D
    let J : X.IdealSheafData := Jcenter t r M D
    let P : Scheme.{u} := Proj (grade (J.ideal V))
    let bproj : P ⟶ X := b₂ t r M D V
    let off : X.Opens := off₂ t r M D
    ∀ (O : X.Opens), O ≤ V.val → O ≤ off →
      ∃ a : O.toScheme ⟶ P, IsPullback a (𝟙 O.toScheme) bproj O.ι ∧
        ∀ b : O.toScheme ⟶ P, b ≫ bproj = O.ι → b = a := by
  intro X J P bproj off O hV hO
  have H := BiranII.OriginalFirstPhysicalSecondAffineSeam.actual_second_affine_seam_cartesian
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M D V O hV hO
  exact ⟨_, H, fun b hb => unique_lift_over_open_of_identity_square H b hb⟩

end
end BiranII.OriginalFirstPhysicalSecondAffineSeamUniqueLift
