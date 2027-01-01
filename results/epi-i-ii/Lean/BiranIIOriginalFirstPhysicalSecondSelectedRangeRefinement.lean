import BiranIIOriginalFirstPhysicalSecondBaseRefinement

/-! The old selected native τ-open still contains the actual affine chart
after the same principal refinement of the original base. -/
namespace BiranII.OriginalFirstPhysicalSecondSelectedRangeRefinement
open BiranII.OriginalFirstPhysicalSecondBaseRefinement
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



private abbrev physicalSecondRefinementBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "f" t:arg => (pullback.snd Pu (mu t))

local notation "B" t:arg D:arg => (pullback (f t) (Scheme.Opens.ι D))
local notation "cmp" => (originalFirstPhysicalSecondBaseRefinement (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_second_selected_range_on_refinement
    (t : R) {D E : (physicalSecondRefinementBase R).Opens} (hED : E ≤ D)
    (V : (B t D).affineOpens)
    {U : Scheme.{u}} (j : U ⟶ pullback Pu (mu t)) [IsOpenImmersion j]
    (hV : V.val ≤ (pullback.fst (f t) D.ι) ⁻¹ᵁ j.opensRange) :
    cmp t hED ⁻¹ᵁ V.val ≤ (pullback.fst (f t) E.ι) ⁻¹ᵁ j.opensRange := by
  let X₀ : Scheme.{u} := pullback Pu (mu t)
  let X : Scheme.{u} := B t D
  let X' : Scheme.{u} := B t E
  let xD : X ⟶ X₀ := pullback.fst (f t) D.ι
  let xE : X' ⟶ X₀ := pullback.fst (f t) E.ι
  let β : X' ⟶ X := cmp t hED
  have hβ : β ≫ xD = xE :=
    (actual_original_first_physical_second_base_refinement_projections
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t hED).1
  change β ⁻¹ᵁ V.val ≤ xE ⁻¹ᵁ j.opensRange
  rw [← hβ, Scheme.Hom.comp_preimage]
  exact β.preimage_mono hV

end
end BiranII.OriginalFirstPhysicalSecondSelectedRangeRefinement
