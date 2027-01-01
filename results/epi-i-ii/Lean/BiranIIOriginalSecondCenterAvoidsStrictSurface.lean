import BiranIIOriginalFirstRegisteredMarkStrictSurfaceAvoidance
import BiranIIOriginalSecondCenterOwnAffinesCover

namespace BiranII.OriginalSecondCenterAvoidsStrictSurface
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

local notation "m" => (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI)
  (avoid := avoid) (owns := owns))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))




open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open scoped BigOperators

local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))


open BiranII.OriginalFirstRegisteredMarkStrictSurfaceAvoidance
open BiranII.OriginalSecondCenterOwnAffinesCover
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstPrebaseSurfaceZeroSection
open BiranII.OriginalAbsoluteFirstCenterCover

local notation "z₀" => (BiranII.OriginalPointedCoordinateGraph.parameterZero (k := k))
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

/-- The exact second-center support is disjoint from the pullback of the
actual first strict surface to the existing common open parameter family.
The statement precedes cutting the parameter, so it applies after either
of the original base changes without a reducedness assumption. -/
theorem actual_original_second_center_support_disjoint_first_strict_surface
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (hProper : IsProper Pu)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = z₀)
    (E : (physicalSecondReesBase R).Opens) :
    let X₀ := pullback Pu (mu t)
    let pX : X₀ ⟶ physicalSecondReesBase R := pullback.snd Pu (mu t)
    let X' := pullback pX E.ι
    let c : X' ⟶ _ := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let Istr := ((U.ι ≫ pullback.fst Pu z₀).ker).comap c
    Disjoint (Istr.support : Set ↥X') ((Jcenter t r M E).support : Set ↥X') := by
  intro X₀ pX X' c U Istr
  let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := q t r M E
  let J₂ : X'.IdealSheafData := Jcenter t r M E
  let Ipre := (U.ι ≫ pullback.fst Pu z₀).ker
  have hm (a : Σ i, Marks i) :
      Ipre.comap (m t r M a ≫ pullback.fst Pu (mu t)) = ⊤ :=
    actual_original_registered_first_mark_misses_strict_surface
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper a.1 t r (M a.1 a.2)
  have hu (a : Σ i, Marks i) : Istr.comap (qE a) = ⊤ := by
    have he : qE a ≫ pullback.fst pX E.ι = E.ι ≫ m t r M a :=
      (actual_original_first_physical_sigma_open_mark_projections
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E a).1
    have hf : qE a ≫ c = E.ι ≫ (m t r M a ≫ pullback.fst Pu (mu t)) := by
      change qE a ≫ (pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)) =
        E.ι ≫ (m t r M a ≫ pullback.fst Pu (mu t))
      rw [← Category.assoc, he, Category.assoc]
    change (Ipre.comap c).comap (qE a) = ⊤
    rw [← Scheme.IdealSheafData.comap_comp, hf, Scheme.IdealSheafData.comap_comp,
      hm a, Scheme.IdealSheafData.comap_top]
  have hs : (J₂.support : Set ↥X') = ⋃ a, Set.range (qE a) :=
    actual_original_second_center_support_equals_mark_ranges
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E
  change Disjoint (Istr.support : Set ↥X') (J₂.support : Set ↥X')
  apply Set.disjoint_left.mpr
  intro z hz hz'
  rw [hs] at hz'
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hz'
  obtain ⟨y, rfl⟩ := ha
  have he : y ∈ (Istr.comap (qE a)).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hz
  rw [hu a, Scheme.IdealSheafData.support_top] at he
  exact he

end
end BiranII.OriginalSecondCenterAvoidsStrictSurface
