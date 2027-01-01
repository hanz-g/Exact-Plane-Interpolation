import BiranIIOriginalFirstPhysicalSigmaGoodOpenCenter

/-! Isolate the actual second-center components over a common smaller
neighborhood of the same selected point. The excluded sets are the whole
other marked images; only containment of the wanted mark is open-shrunk. -/
namespace BiranII.OriginalFirstPhysicalSecondCenterIsolatingNeighborhoods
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

theorem exists_original_first_physical_second_center_isolating_neighborhoods
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar)
    (D : (physicalSecondIsolatingBase R).Opens) (hD : D ≤ good t r M h0)
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ D) :
    let B : Scheme.{u} := pullback (f t) D.ι
    let z : ↥D.toScheme := ⟨Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k), hs⟩
    ∃ (V : (Σ i, Marks i) → B.affineOpens) (W : D.toScheme.Opens),
      z ∈ W ∧
      (∀ a, W ≤ (q t r M D a) ⁻¹ᵁ (V a).val) ∧
      (∀ a b, a ≠ b → Disjoint ((V a).val : Set B) (Set.range (q t r M D b))) := by
  classical
  let B : Scheme.{u} := pullback (f t) D.ι
  let L : Scheme.{u} := D.toScheme
  let z : ↥L := ⟨Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k), hs⟩
  let ν : Type (max w w') := Σ i, Marks i
  let _ : Finite ν := inferInstanceAs (Finite (Σ i, Marks i))
  let Q : ν → (L ⟶ B) := q t r M D
  have hdisj : Pairwise (fun a b : ν => Disjoint (Set.range (Q a)) (Set.range (Q b))) :=
    actual_original_first_physical_sigma_good_open_mark_ranges (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M h0 D hD
  have hclosed (b : ν) : IsClosed (Set.range (Q b)) := by
    let _ : IsClosedImmersion (Q b) :=
      actual_original_first_physical_sigma_open_mark_closed (π := π) (A := A) (v := v) (hv := hv)
        (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M h0 D b
    exact (Q b).isClosedEmbedding.isClosed_range
  have hown (a : ν) : ∃ V : B.affineOpens, Q a z ∈ V.val ∧
      ∀ b : ν, a ≠ b → Disjoint (V.val : Set B) (Set.range (Q b)) := by
    let Bad : Set B := ⋃ b : {b : ν // b ≠ a}, Set.range (Q b.val)
    have hBad : IsClosed Bad := isClosed_iUnion_of_finite (fun b => hclosed b.val)
    have hz : Q a z ∈ Badᶜ := by
      change Q a z ∉ ⋃ b : {b : ν // b ≠ a}, Set.range (Q b.val)
      intro ha
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp ha
      exact Set.disjoint_left.mp (hdisj (Ne.symm b.property)) ⟨z, rfl⟩ hb
    obtain ⟨_, ⟨V, hV, rfl⟩, ha, hle⟩ :=
      B.isBasis_affineOpens.exists_subset_of_mem_open hz hBad.isOpen_compl
    refine ⟨⟨V, hV⟩, ha, fun b hab => Set.disjoint_left.mpr ?_⟩
    intro x hxV hxb
    have hxB : x ∈ Bad := Set.mem_iUnion.mpr ⟨⟨b, Ne.symm hab⟩, hxb⟩
    exact (hle hxV) hxB
  let V (a : ν) : B.affineOpens := Classical.choose (hown a)
  let U (a : ν) : L.Opens := (Q a) ⁻¹ᵁ (V a).val
  let W : L.Opens := ⟨⋂ a : ν, (U a : Set L), isOpen_iInter_of_finite (fun a => (U a).2)⟩
  refine ⟨V, W, ?_, ?_, fun a => (Classical.choose_spec (hown a)).2⟩
  · change z ∈ ⋂ a : ν, (U a : Set L)
    exact Set.mem_iInter.mpr (fun a => (Classical.choose_spec (hown a)).1)
  · intro a y hy
    change y ∈ ⋂ a : ν, (U a : Set L) at hy
    exact Set.mem_iInter.mp hy a

end
end BiranII.OriginalFirstPhysicalSecondCenterIsolatingNeighborhoods
