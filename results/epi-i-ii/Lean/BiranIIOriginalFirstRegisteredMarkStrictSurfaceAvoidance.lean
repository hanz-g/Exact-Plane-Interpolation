import BiranIIOriginalFirstPrebaseStrictSurfaceOnTau
import BiranIIOriginalFirstPhysicalRosterEntry

namespace BiranII.OriginalFirstRegisteredMarkStrictSurfaceAvoidance
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)


open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal



open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstStandardReesZeroFibre

open BiranII.OriginalFirstPrebaseNativeTauExceptionalChart
open BiranII.ReesCutRestrictedImage

local notation "mark" i:arg => (originalSurfaceZeroRosterMark
  (π := π) (p := p) (hbase := hbase) i)

open BiranII.OriginalFirstPrebaseStrictSurfaceOnTau

open BiranII.OriginalFirstGluedPhysicalTauChart
open BiranII.OriginalFirstGluedGraphArrow BiranII.OriginalFirstReesGraphTauLift
open BiranII.OriginalFirstPhysicalRosterEntry

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (owns := owns))
local notation "Rf" => (originalFirstPhysicalRosterEntryRelative (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "Lf" => (originalFirstGluedGraphArrow (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

/-- The original registered mark, on the whole native family over its
existing parameter ring, misses the actual first strict surface. -/
theorem actual_original_registered_first_mark_misses_strict_surface
    (hProper : IsProper Pu) (i : ι) (t : R) (r : R →+* k) (M : Entry i t r) :
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    ((U.ι ≫ m₀).ker).comap
      (Rf i t r M ≫ pullback.fst Pu (originalGluedCommonParameter (k := k) t)) = ⊤ := by
  intro U
  let hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i := actual_first_center_chart_tau_mem
    (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i)
    (I := I) (hI := hI) (avoid := avoid i) (hp := owns i)
  let _ : Algebra (Polynomial (A i)) R := M.graph.toAlgebra
  let θ : Hi i hx →ₐ[Polynomial (A i)] R :=
    originalFirstGraphTauRingLift (v := v i) (π := π) (hv := hv i) (I := I)
      M.graph hx M.centerImage M.regular
  let q : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (Hi i hx)) :=
    Spec.map (CommRingCat.ofHom θ.toRingHom)
  have h₁ : Rf i t r M ≫ pullback.fst Pu (originalGluedCommonParameter (k := k) t) =
      Lf i M.graph hx M.centerImage M.regular :=
    (actual_original_relative_graph_projections
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i M.graph hx M.centerImage M.regular
      t M.parameter M.scalars).1
  have h₂ : Lf i M.graph hx M.centerImage M.regular = q ≫ std i hx :=
    actual_original_first_glued_graph_factors_physical_tau
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i M.graph hx M.centerImage M.regular
  have h₃ : ((U.ι ≫ m₀).ker).comap (std i hx) = ⊤ :=
    actual_original_first_prebase_strict_surface_ideal_is_unit_on_tau
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper i
  rw [h₁, h₂, Scheme.IdealSheafData.comap_comp, h₃, Scheme.IdealSheafData.comap_top]

end
end BiranII.OriginalFirstRegisteredMarkStrictSurfaceAvoidance
