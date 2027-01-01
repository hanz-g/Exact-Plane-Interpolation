import BiranIIOriginalFirstPhysicalSecondTauMarkCover
import BiranIIOriginalFirstPhysicalSecondCenterSupport

/-! The actual second center factors through the union of native tau arms. -/
namespace BiranII.OriginalFirstPhysicalSecondCenterTauCover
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

private abbrev physicalSecondTauWholeBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "f" t:arg => (pullback.snd Pu (mu t))


open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
local notation "B" t:arg D:arg => (pullback (f t) (Scheme.Opens.ι D))
local notation "J₂" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))


open BiranII.OriginalFirstPhysicalSecondCenterSupport BiranII.OriginalFirstPhysicalSecondTauMarkCover
local notation "τopen" => (originalFirstPhysicalSecondTauUnion (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "τpatch" => (originalFirstPhysicalSecondTauPatch (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_first_physical_second_center_support_in_tau
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) (D : (physicalSecondTauWholeBase R).Opens) :
    ((J₂ t r M D).support : Set ↥(B t D)) ⊆ (τopen t D : Set ↥(B t D)) := by
  rw [actual_first_physical_second_center_support (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M h0 D]
  intro x hx
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
  have hm : x ∈ (τpatch t D b.1 : Set ↥(B t D)) :=
    actual_original_second_mark_range_in_own_tau_patch (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M D b hb
  have hle : τpatch t D b.1 ≤ τopen t D :=
    le_iSup (fun i => τpatch t D i) b.1
  exact hle hm

/-- Factor the actual closed subscheme, not just its point set, through W_tau. -/
def originalFirstPhysicalSecondCenterIntoTau
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) (D : (physicalSecondTauWholeBase R).Opens) :
    (J₂ t r M D).subscheme ⟶ (τopen t D).toScheme :=
  IsOpenImmersion.lift (Scheme.Opens.ι (τopen t D)) (J₂ t r M D).subschemeι (by
    rw [Scheme.IdealSheafData.range_subschemeι]
    intro x hx
    exact ⟨⟨x, actual_first_physical_second_center_support_in_tau (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M h0 D hx⟩, rfl⟩)

theorem actual_first_physical_second_center_into_tau_fac
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) (D : (physicalSecondTauWholeBase R).Opens) :
    originalFirstPhysicalSecondCenterIntoTau (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M h0 D ≫
      Scheme.Opens.ι (τopen t D) = (J₂ t r M D).subschemeι :=
  IsOpenImmersion.lift_fac _ _ _

def originalFirstPhysicalSecondCenterOffSupport
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r) (D : (physicalSecondTauWholeBase R).Opens) :
    (B t D).Opens :=
  ⟨((J₂ t r M D).support : Set ↥(B t D))ᶜ, (J₂ t r M D).support.isClosed.isOpen_compl⟩

local notation "off₂" => (originalFirstPhysicalSecondCenterOffSupport (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_first_physical_second_center_tau_off_cover
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) (D : (physicalSecondTauWholeBase R).Opens) :
    τopen t D ⊔ off₂ t r M D = ⊤ := by
  apply top_unique
  intro x _
  by_cases hx : x ∈ (J₂ t r M D).support
  · exact (show τopen t D ≤ τopen t D ⊔ off₂ t r M D from le_sup_left)
      (actual_first_physical_second_center_support_in_tau (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M h0 D hx)
  · exact (show off₂ t r M D ≤ τopen t D ⊔ off₂ t r M D from le_sup_right) hx

theorem actual_first_physical_second_center_unit_off_support
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r) (D : (physicalSecondTauWholeBase R).Opens) :
    (J₂ t r M D).comap (Scheme.Opens.ι (off₂ t r M D)) = ⊤ := by
  let O := off₂ t r M D
  let J := J₂ t r M D
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  change (J.comap (Scheme.Opens.ι O)).support = ⊥
  rw [Scheme.IdealSheafData.support_comap]
  ext x
  change (O.ι x ∈ J.support) ↔ x ∈ (⊥ : TopologicalSpace.Closeds ↥(O.toScheme))
  have hnot : O.ι x ∉ J.support := x.property
  exact ⟨fun hx => (hnot hx).elim, fun hx => (show False from hx).elim⟩

end
end BiranII.OriginalFirstPhysicalSecondCenterTauCover
