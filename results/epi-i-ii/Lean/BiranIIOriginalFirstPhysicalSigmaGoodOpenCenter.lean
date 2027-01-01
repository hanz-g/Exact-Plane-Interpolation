import BiranIIOriginalFirstPhysicalSigmaGoodOpenMarks
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The scheme-theoretic union of the actual original marked sections on
one common good open, in the actual relative first-family base change. -/
namespace BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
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

private abbrev physicalCenterGoodOpenBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "S" => (physicalCenterGoodOpenBase R)
local notation "f" t:arg => (pullback.snd Pu (mu t))
local notation "m" => (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI)
  (avoid := avoid) (owns := owns))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "good" => (originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_first_physical_sigma_good_open_mark_ranges [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) (D : (physicalCenterGoodOpenBase R).Opens)
    (hD : D ≤ good t r M h0) :
    Pairwise (fun a b : Σ i, Marks i =>
      Disjoint (Set.range (q t r M D a)) (Set.range (q t r M D b))) := by
  let T : Scheme.{u} := pullback Pu (mu t)
  let U : Scheme.{u} := D.toScheme
  let B : Scheme.{u} := pullback (f t) D.ι
  let c : B ⟶ T := pullback.fst (f t) D.ι
  let d : B ⟶ U := pullback.snd (f t) D.ι
  let m₀ : (Σ i, Marks i) → (S ⟶ T) := m t r M
  let q₀ : (Σ i, Marks i) → (U ⟶ B) := q t r M D
  have hc (j : Σ i, Marks i) (z : ↥U) : c (q₀ j z) = m₀ j (D.ι z) :=
    (Scheme.Hom.comp_apply (q₀ j) c z).symm.trans
      ((congrArg (fun a : U ⟶ T => a z) (actual_original_first_physical_sigma_open_mark_projections
        (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M D j).1).trans
        (Scheme.Hom.comp_apply D.ι (m₀ j) z))
  have hd (j : Σ i, Marks i) (z : ↥U) : d (q₀ j z) = z :=
    (Scheme.Hom.comp_apply (q₀ j) d z).symm.trans
      ((congrArg (fun a : U ⟶ U => a z) (actual_original_first_physical_sigma_open_mark_projections
        (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M D j).2).trans
        (show (𝟙 U : U ⟶ U) z = z from rfl))
  have hclosed (j : Σ i, Marks i) : IsClosedImmersion (m₀ j) :=
    (actual_original_first_physical_roster_entry_closed (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) j.1 t r (M j.1 j.2) h0).1
  have hsec (j : Σ i, Marks i) : m₀ j ≫ f t = 𝟙 S := pullback.lift_snd _ _ _
  intro a b hab
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨x, hx⟩ ⟨y, hy⟩
  have hq : q₀ a x = q₀ b y := hx.trans hy.symm
  have hxy : x = y := (hd a x).symm.trans ((congrArg d hq).trans (hd b y))
  subst y
  have hdx : D.ι x ∈ D := x.property
  have hgood : D.ι x ∈ closedSectionRosterGoodOpen m₀ hclosed := hD hdx
  have hpair : Pairwise (fun a b : Σ i, Marks i => m₀ a (D.ι x) ≠ m₀ b (D.ι x)) :=
    (mem_closedSectionRosterGoodOpen_iff m₀ hclosed (f t) hsec (D.ι x)).mp hgood
  exact hpair hab ((hc a x).symm.trans ((congrArg c hq).trans (hc b x)))

def originalFirstPhysicalSigmaGoodOpenCenterIdeal (t : R) (r : R →+* k)
    (M : ∀ i, Marks i → Entry i t r) (D : (physicalCenterGoodOpenBase R).Opens) : (pullback (f t) D.ι).IdealSheafData :=
  ⨅ a, (q t r M D a).ker

local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_first_physical_sigma_good_open_center_kernel
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r) (D : (physicalCenterGoodOpenBase R).Opens) :
    ((Jcenter t r M D).subschemeι).ker = ⨅ a, (q t r M D a).ker := by
  change ((Jcenter t r M D).subschemeι).ker = Jcenter t r M D
  rw [Scheme.IdealSheafData.ker_subschemeι]

theorem actual_original_first_physical_sigma_good_open_center_universal
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r) (D : (physicalCenterGoodOpenBase R).Opens)
    (J : (pullback (f t) D.ι).IdealSheafData) :
    J ≤ Jcenter t r M D ↔ ∀ a, J ≤ (q t r M D a).ker :=
  le_iInf_iff

end
end BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
