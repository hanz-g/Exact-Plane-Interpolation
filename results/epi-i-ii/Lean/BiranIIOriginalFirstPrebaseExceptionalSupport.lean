import BiranIIOriginalFirstPrebaseExceptionalFibre
import BiranIIOriginalFirstPrebaseStrictSurfaceImage

/-! A supported point of the actual closed labelled E_i projects to
the very same original product mark (p_i,0). -/
namespace BiranII.OriginalFirstPrebaseExceptionalSupport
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

local notation "Xb" => (pullback π (originalParameterProjection k))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)


open BiranII.OriginalFirstPrebaseExceptionalFibre

open BiranII.OriginalFirstPrebaseStrictSurfaceImage

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)

theorem actual_original_first_prebase_exceptional_support_projects_to_label
    (i : ι) :
    ∀ z : ↥(Zb), z ∈ ((emb i).ker.support : Set ↥(Zb)) →
      proj z ∈ Set.range (mark i) := by
  let E := pullback uY (p i)
  let β : E ⟶ Zb := emb i
  let κ : E ⟶ Spec (CommRingCat.of k) := pullback.snd uY (p i)
  let _ : IsClosedImmersion (pullback.fst uY (p i)) :=
    actual_original_first_prebase_exceptional_fibre_closed (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i
  let _ : IsClosedImmersion m₀ :=
    actual_original_first_prebase_absolute_cut_closed (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  let _ : IsClosedImmersion β := by
    change IsClosedImmersion (pullback.fst uY (p i) ≫ m₀)
    infer_instance
  have hSupp : (β.ker.support : Set ↥(Zb)) = Set.range β := by
    rw [Scheme.Hom.support_ker]
    exact β.isClosedEmbedding.isClosed_range.closure_eq
  have H : IsPullback β κ proj (mark i) :=
    actual_original_first_prebase_exceptional_fibre_cartesian (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i
  intro z hz
  change z ∈ (β.ker.support : Set ↥(Zb)) at hz
  rw [hSupp] at hz
  obtain ⟨b, rfl⟩ := hz
  refine ⟨κ b, ?_⟩
  exact (Scheme.Hom.comp_apply κ (mark i) b).symm.trans
    ((congrArg (fun (u : E ⟶ Xb) => u b) H.w.symm).trans
      (Scheme.Hom.comp_apply β proj b))

end
end BiranII.OriginalFirstPrebaseExceptionalSupport
