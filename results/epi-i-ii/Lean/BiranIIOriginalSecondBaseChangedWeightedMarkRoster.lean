import BiranIIOriginalCommonPrincipalParameterZero
import BiranIIOriginalFirstPhysicalSigmaGoodOpenMarks
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import BiranIINativeSelectedClosedMarkedScalar

/-! The actual same original closed marked roster after any scalar branch of the literal selected E. In particular the formal fraction branch yields the original distinct generic field marks and weighted ideal. No new roster. -/
namespace BiranII.OriginalSecondBaseChangedWeightedMarkRoster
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

local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))




open BiranII.OriginalCommonPrincipalParameterZero BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalPointedCoordinateGraph

open BiranII.NativeSelectedClosedMarkedScalar
open scoped BigOperators
theorem actual_original_second_base_changed_weighted_mark_roster
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    {S' : Scheme.{u}} (g : S' ⟶ E.toScheme)
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ) :
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := q t r M E
    ∀ (V : (Σ i, Marks i) → X'.affineOpens)
      (_hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ qE a ⁻¹ᵁ (V a).val)
      (_hOther : ∀ a b, b ≠ a → Disjoint ((V a).val : Set ↥X') (Set.range (qE b))),
    let T := pullback pE g
    let f := pullback.fst pE g
    let rT := pullback.snd pE g
    let K := (∏ a ∈ s, (qE a).ker ^ weight a).comap f
    ∃ mSel : (Σ i, Marks i) → (S' ⟶ T),
      (∀ a, IsPullback (mSel a) g f (qE a) ∧ mSel a ≫ rT = 𝟙 S' ∧
        IsClosedImmersion (mSel a) ∧ (mSel a).ker = (qE a).ker.comap f) ∧
      Pairwise (fun a b => Disjoint (((mSel a).ker).support : Set ↥T) (((mSel b).ker).support : Set ↥T)) ∧
      K = ∏ a ∈ s, (mSel a).ker ^ weight a := by
  intro X₀ pX X' pE qE V hOwn hOther T f rT K
  have hSection (a : Σ i, Marks i) : qE a ≫ pE = 𝟙 E.toScheme :=
    (actual_original_first_physical_sigma_open_mark_projections
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M E a).2
  let hClosed (a : Σ i, Marks i) : IsClosedImmersion (qE a) :=
    actual_original_first_physical_sigma_open_mark_closed
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E a
  let _ : ∀ a, IsClosedImmersion (qE a) := hClosed
  obtain ⟨mSel,hm,hK⟩ := actual_native_selected_weighted_closed_marks pE g qE hSection s weight
  have hR (a : Σ i, Marks i) : ((qE a).ker.support : Set ↥X') = Set.range (qE a) := by
    let _ : IsClosedImmersion (qE a) := hClosed a
    rw [Scheme.Hom.support_ker, (qE a).isClosedEmbedding.isClosed_range.closure_eq]
  have hDisj (a b : Σ i, Marks i) (hab : a ≠ b) :
      Disjoint (((qE a).ker).support : Set ↥X') (((qE b).ker).support : Set ↥X') := by
    rw [hR,hR]
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨z,rfl⟩ := hx
    exact Set.disjoint_left.mp (hOther a b hab.symm) (hOwn a (TopologicalSpace.Opens.mem_top z)) hy
  refine ⟨mSel,hm,?_,hK⟩
  intro a b hab
  rw [(hm a).2.2.2,(hm b).2.2.2]
  simp only [Scheme.IdealSheafData.support_comap]
  exact Set.disjoint_left.mpr (fun x hx hy => Set.disjoint_left.mp (hDisj a b hab) hx hy)

end
end BiranII.OriginalSecondBaseChangedWeightedMarkRoster
