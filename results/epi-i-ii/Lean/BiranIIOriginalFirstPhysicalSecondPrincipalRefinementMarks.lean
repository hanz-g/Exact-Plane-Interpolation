import BiranIIOriginalFirstPhysicalSecondPrincipalAffineRefinement

/-! Transport the actual second-center ideal along the same original open
refinement. Each summand comes from the Cartesian square of its own
original marked section before taking the finite intersection. -/
namespace BiranII.OriginalFirstPhysicalSecondPrincipalRefinementMarks
open BiranII.OriginalFirstPhysicalSecondBaseRefinement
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

private abbrev physicalSecondCenterTransportBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "f" t:arg => (pullback.snd Pu (mu t))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "B" t:arg D:arg => (pullback (f t) (Scheme.Opens.ι D))
local notation "inc" h:arg => (Scheme.homOfLE (physicalSecondCenterTransportBase R) h)
local notation "cmp" => (originalFirstPhysicalSecondBaseRefinement (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
open BiranII.OriginalFirstPhysicalSecondPrincipalAffineRefinement

/-- Under the actual principal refinement, the original marked section and all foreign exclusions restrict to the same affine chart. -/
theorem actual_original_second_principal_refinement_same_marks
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondCenterTransportBase R).Opens) (δ : R)
    (h : (PrimeSpectrum.basicOpen δ : (physicalSecondCenterTransportBase R).Opens) ≤ D)
    (V : (B t D).affineOpens) (a : Σ i, Marks i) :
    let E : (physicalSecondCenterTransportBase R).Opens := PrimeSpectrum.basicOpen δ
    let β : B t E ⟶ B t D := cmp t h
    let V' : (B t E).affineOpens :=
      ⟨β ⁻¹ᵁ V.val, actual_original_second_principal_refinement_preimage_affine
        (π := π) (A := A) (v := v) (hv := hv)
        (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t D δ h V⟩
    (⊤ : E.toScheme.Opens) ≤ (inc h ≫ q t r M D a) ⁻¹ᵁ V.val →
    (∀ b : Σ i, Marks i, b ≠ a →
      Disjoint (V.val : Set ↥(B t D)) (Set.range (q t r M D b))) →
    ((⊤ : E.toScheme.Opens) ≤ (q t r M E a) ⁻¹ᵁ V'.val) ∧
    (∀ b : Σ i, Marks i, b ≠ a →
      Disjoint (V'.val : Set ↥(B t E)) (Set.range (q t r M E b))) := by
  intro E β V' hBefore hOthers
  let α : E.toScheme ⟶ D.toScheme := inc h
  have hm (b : Σ i, Marks i) : q t r M E b ≫ β = α ≫ q t r M D b :=
    actual_original_first_physical_second_base_refinement_mark
      (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M h b
  constructor
  · change (⊤ : E.toScheme.Opens) ≤ (q t r M E a) ⁻¹ᵁ β ⁻¹ᵁ V.val
    rw [← Scheme.Hom.comp_preimage, hm a]
    exact hBefore
  · intro b hb
    apply Set.disjoint_left.mpr
    intro x hx hy
    change β x ∈ V.val at hx
    obtain ⟨y, hy⟩ := hy
    have he : β (q t r M E b y) = q t r M D b (α y) := by
      simpa only [Scheme.Hom.comp_apply] using
        congrArg (fun (arrow : E.toScheme ⟶ B t D) => arrow y) (hm b)
    have hx' : β x ∈ Set.range (q t r M D b) :=
      ⟨α y, he.symm.trans (congrArg (fun z : ↥(B t E) => β z) hy)⟩
    exact Set.disjoint_left.mp (hOthers b hb) hx hx'

end
end BiranII.OriginalFirstPhysicalSecondPrincipalRefinementMarks
