import BiranIIOriginalFirstPhysicalSigmaGoodOpenMarks
import BiranIIOriginalFirstGluedRelativeTauProjection

/-! Every actual restricted mark lies in its own native unpruned tau patch. -/
namespace BiranII.OriginalFirstPhysicalSecondTauMarkCover
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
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
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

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

private abbrev physicalTauCoverBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "S" => (physicalTauCoverBase R)
local notation "f" t:arg => (pullback.snd Pu (mu t))
local notation "m" => (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI)
  (avoid := avoid) (owns := owns))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))


open BiranII.OriginalFirstGluedPhysicalTauChart BiranII.OriginalFirstGluedRelativeTauProjection
local notation "B" t:arg D:arg => (pullback (f t) (Scheme.Opens.ι D))
local notation "chart" => (originalFirstGluedPhysicalTauChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "Hτ" j:arg h:arg =>
  (HomogeneousLocalization.Away (grade (Jb j)) (monomialDegreeOne h))

include avoid hI owns in
private theorem selectedFirstPhysicalTauMem (j : ι) : (Polynomial.X : Polynomial (A j)) ∈ Jb j :=
  actual_first_center_chart_tau_mem (v := v j) (π := π) (hv := hv j) (I := I)
    (p := p) (hbase := hbase) (i := j) (avoid := avoid j) (hI := hI) (hp := owns j)

local notation "hx" j:arg => (selectedFirstPhysicalTauMem (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) j)

def originalFirstPhysicalSecondTauCoverForget (t : R) (D : (physicalTauCoverBase R).Opens) :
    B t D ⟶ Zb :=
  pullback.fst (f t) D.ι ≫ pullback.fst Pu (mu t)

local notation "forget" => (originalFirstPhysicalSecondTauCoverForget (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

def originalFirstPhysicalSecondTauPatch (t : R) (D : (physicalTauCoverBase R).Opens) (j : ι) :
    (B t D).Opens :=
  let e := chart j (hx j)
  let _ : IsOpenImmersion e :=
    actual_original_first_glued_physical_tau_open (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) j (hx j)
  (forget t D) ⁻¹ᵁ e.opensRange

local notation "patch" => (originalFirstPhysicalSecondTauPatch (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

/-- In general a union of physical tau arms, not one common affine chart. -/
def originalFirstPhysicalSecondTauUnion (t : R) (D : (physicalTauCoverBase R).Opens) :
    (B t D).Opens :=
  ⨆ j, patch t D j

theorem actual_original_second_mark_range_in_own_tau_patch
    (t : R) (r : R →+* k) (M : ∀ j, Marks j → Entry j t r)
    (D : (physicalTauCoverBase R).Opens) (b : Σ j, Marks j) :
    Set.range (q t r M D b) ⊆ (patch t D b.1 : Set ↥(B t D)) := by
  let U : Scheme.{u} := D.toScheme
  let E : Scheme.{u} := pullback Pu (mu t)
  let X : Scheme.{u} := B t D
  let c : X ⟶ E := pullback.fst (f t) D.ι
  let w : E ⟶ Zb := pullback.fst Pu (mu t)
  let s : S ⟶ E := m t r M b
  let qD : U ⟶ X := q t r M D b
  let M₀ : Entry b.1 t r := M b.1 b.2
  let h : (Polynomial.X : Polynomial (A b.1)) ∈ Jb b.1 := hx b.1
  let _ : Algebra (Polynomial (A b.1)) R := M₀.graph.toAlgebra
  let ℓ : Hτ b.1 h →ₐ[Polynomial (A b.1)] R :=
    originalFirstGraphTauRingLift (v := v b.1) (π := π) (hv := hv b.1)
      (I := I) M₀.graph h M₀.centerImage M₀.regular
  let k₀ : S ⟶ Spec (CommRingCat.of (Hτ b.1 h)) := Spec.map (CommRingCat.ofHom ℓ.toRingHom)
  let e : Spec (CommRingCat.of (Hτ b.1 h)) ⟶ Zb := chart b.1 h
  have hc : qD ≫ c = D.ι ≫ s :=
    (actual_original_first_physical_sigma_open_mark_projections (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M D b).1
  have hw : s ≫ w = k₀ ≫ e :=
    actual_original_relative_graph_projection_through_tau (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      b.1 M₀.graph h M₀.centerImage M₀.regular t M₀.parameter M₀.scalars
  have hArrow : qD ≫ (c ≫ w) = (D.ι ≫ k₀) ≫ e :=
    (Category.assoc qD c w).symm.trans
      ((congrArg (fun z : U ⟶ E => z ≫ w) hc).trans
        ((Category.assoc D.ι s w).trans
          ((congrArg (fun z : S ⟶ Zb => D.ι ≫ z) hw).trans
            (Category.assoc D.ι k₀ e).symm)))
  rintro _ ⟨y, rfl⟩
  change (c ≫ w) (qD y) ∈ Set.range e
  refine ⟨(D.ι ≫ k₀) y, ?_⟩
  have hpoint := congrArg (fun z : U ⟶ Zb => z y) hArrow
  simpa only [Scheme.Hom.comp_apply] using hpoint.symm

end
end BiranII.OriginalFirstPhysicalSecondTauMarkCover
