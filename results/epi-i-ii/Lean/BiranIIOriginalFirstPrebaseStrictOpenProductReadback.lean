import BiranIIOriginalFirstPrebaseStrictSurfaceImage

/-! Exact original first-prebase strict open and its schematic image
ideal as the preimage of the actual off-support under the zero-cut
blowdown to the original parameter product. No change of centre, cut,
or strict-transform model. -/
namespace BiranII.OriginalFirstPrebaseStrictOpenProductReadback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalSurfaceAffineParameterOpen BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalFirstPrebaseSurfaceZeroSection BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι] (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)
variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "strictOpen" => (originalFirstPrebaseStrictSurfaceOpen
  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))
local notation "strictI" => (originalFirstPrebaseStrictSurfaceImageIdeal
  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

include hbase hv hI avoid owns in
theorem actual_original_first_prebase_strict_open_product_preimage :
    strictOpen = (m₀ ≫ proj) ⁻¹ᵁ Wb := by
  have H := actual_original_first_prebase_absolute_zero_surface_cartesian
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
  change uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb) = (m₀ ≫ proj) ⁻¹ᵁ Wb
  calc
    _ = (uY ≫ sY) ⁻¹ᵁ Wb := (Scheme.Hom.comp_preimage uY sY Wb).symm
    _ = _ := congrArg (fun f : pullback Pu z₀ ⟶ Xb => f ⁻¹ᵁ Wb) H.w

include hbase hv hI avoid owns in
theorem actual_original_first_prebase_strict_ideal_product_preimage :
    strictI = (((m₀ ≫ proj) ⁻¹ᵁ Wb).ι ≫ m₀).ker :=
  congrArg (fun U : (pullback Pu z₀).Opens => (U.ι ≫ m₀).ker)
    (actual_original_first_prebase_strict_open_product_preimage
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns))

end
end BiranII.OriginalFirstPrebaseStrictOpenProductReadback
