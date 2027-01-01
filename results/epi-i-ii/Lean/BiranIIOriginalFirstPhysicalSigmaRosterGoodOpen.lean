import BiranIIOriginalFirstPhysicalSigmaRoster
import BiranIIClosedSectionRosterGoodOpen

/-! A genuine principal refinement of the same affine base avoids
collisions of the actual typed physical relative sections. No
reconstruction of the original common ring occurs here. -/
namespace BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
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

local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

open BiranII.OriginalFirstGluedGraphArrow

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)


local notation "zPar" => (parameterZero (k := k))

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

variable [Finite (Σ i, Marks i)]

def originalFirstPhysicalSigmaRosterGoodOpen [IsSeparated π] (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) :
    (Spec (CommRingCat.of R)).Opens :=
  closedSectionRosterGoodOpen (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M) (fun b => (actual_original_first_physical_roster_entry_closed (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    b.1 t r (M b.1 b.2) h0).1)

theorem exists_original_first_physical_sigma_roster_principal_good_open [IsSeparated π] (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar)
    (axis : ∀ i, Fin 2 → Polynomial (A i))
    (haxisMem : ∀ i a, axis i a ∈ Jb i)
    (dir : ∀ i, Marks i → Fin 2 → k)
    (hdir : ∀ i, Pairwise (fun a b : Marks i => dir i a ≠ dir i b))
    (haxes : ∀ i j a, (M i j).graph (axis i a) =
      (M i j).graph Polynomial.X * algebraMap k R (dir i j a))
    (hr : ∀ z : k, r (algebraMap k R z) = z) :
    let S : Scheme.{u} := Spec (CommRingCat.of R)
    let s₀ : ↥S := Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k)
    ∃ d : Γ(S, ⊤), s₀ ∈ S.basicOpen d ∧
      S.basicOpen d ≤ originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M h0 := by
  let S : Scheme.{u} := Spec (CommRingCat.of R)
  let T : Scheme.{u} := pullback Pu (mu t)
  let f : T ⟶ S := pullback.snd Pu (mu t)
  let r₀ : ↥S := Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k)
  let m : (Σ i, Marks i) → (S ⟶ T) := originalFirstPhysicalSigmaRosterRelative (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M
  have hclosed (b : Σ i, Marks i) : IsClosedImmersion (m b) :=
    (actual_original_first_physical_roster_entry_closed (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      b.1 t r (M b.1 b.2) h0).1
  have hsec (b : Σ i, Marks i) : m b ≫ f = 𝟙 S := pullback.lift_snd _ _ _
  have hpair : Pairwise (fun a b : Σ i, Marks i => m a r₀ ≠ m b r₀) :=
    actual_original_first_physical_sigma_roster_selected_pairwise (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      t r M h0 axis haxisMem dir hdir haxes hr
  let _ : IsAffine S := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  exact exists_principal_closedSectionRosterGoodOpen m hclosed f hsec r₀ hpair

end
end BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
