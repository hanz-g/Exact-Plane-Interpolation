import BiranIIOriginalFirstPhysicalSecondCenterIsolatingNeighborhoods

namespace BiranII.OriginalFirstPhysicalSecondSelectedIsolation
open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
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

private abbrev physicalSecondIsolatingBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "f" t:arg => (pullback.snd Pu (mu t))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "good" => (originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPhysicalSecondCenterIsolatingNeighborhoods

theorem exists_original_second_center_isolations_inside_selected_open
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (_h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar)
    (D : (physicalSecondIsolatingBase R).Opens) (_hD : D ≤ good t r M _h0)
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ D) :
    let X : Scheme.{u} := pullback (f t) D.ι
    let z : ↥D.toScheme := ⟨Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k), hs⟩
    let marks : (Σ i, Marks i) → (D.toScheme ⟶ X) := q t r M D
    ∀ (U : (Σ i, Marks i) → X.Opens), (∀ a, marks a z ∈ U a) →
      ∃ (V : (Σ i, Marks i) → X.affineOpens) (W : D.toScheme.Opens),
        z ∈ W ∧ (∀ a, (V a).val ≤ U a) ∧
        (∀ a, W ≤ (marks a) ⁻¹ᵁ (V a).val) ∧
        (∀ a b, a ≠ b → Disjoint ((V a).val : Set ↥X) (Set.range (marks b))) := by
  classical
  intro X z marks U hsel
  obtain ⟨V₀, W₀, hz₀, hown₀, hmiss₀⟩ :=
    exists_original_first_physical_second_center_isolating_neighborhoods (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M _h0 D _hD hs
  have choice (a : Σ i, Marks i) : ∃ V : X.affineOpens,
      marks a z ∈ V.val ∧ V.val ≤ (V₀ a).val ⊓ U a := by
    have hzV : marks a z ∈ (V₀ a).val := hown₀ a hz₀
    let T : X.Opens := (V₀ a).val ⊓ U a
    have hzT : marks a z ∈ T := TopologicalSpace.Opens.mem_inf.mpr ⟨hzV, hsel a⟩
    obtain ⟨_, ⟨L, hL, rfl⟩, hzL, hLT⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hzT T.2
    exact ⟨⟨L, hL⟩, hzL, hLT⟩
  let V : (Σ i, Marks i) → X.affineOpens := fun a => Classical.choose (choice a)
  let A : (Σ i, Marks i) → D.toScheme.Opens := fun a => (marks a) ⁻¹ᵁ (V a).val
  let W : D.toScheme.Opens :=
    ⟨⋂ a : (Σ i, Marks i), (A a : Set ↥D.toScheme), isOpen_iInter_of_finite (fun a => (A a).2)⟩
  refine ⟨V, W, ?_, ?_, ?_, ?_⟩
  · change z ∈ ⋂ a : (Σ i, Marks i), (A a : Set ↥D.toScheme)
    exact Set.mem_iInter.mpr (fun a => (Classical.choose_spec (choice a)).1)
  · intro a
    exact (Classical.choose_spec (choice a)).2.trans inf_le_right
  · intro a y hy
    change y ∈ ⋂ b : (Σ i, Marks i), (A b : Set ↥D.toScheme) at hy
    exact Set.mem_iInter.mp hy a
  · intro a b hab
    have hsub : (V a).val ≤ (V₀ a).val :=
      (Classical.choose_spec (choice a)).2.trans inf_le_left
    exact Set.disjoint_left.mpr (fun _ hx hb =>
      Set.disjoint_left.mp (hmiss₀ a b hab) (hsub hx) hb)

end
end BiranII.OriginalFirstPhysicalSecondSelectedIsolation
