import BiranIIOriginalFirstPhysicalSecondSelectedIsolation

namespace BiranII.OriginalFirstPhysicalSecondSelectedPrincipalBase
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
open BiranII.OriginalFirstPhysicalSecondSelectedIsolation

/-- One principal refinement in the original parameter scheme holds all the selected actual marks. -/
theorem exists_original_second_selected_isolations_over_principal_base
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar)
    (D : (physicalSecondIsolatingBase R).Opens) (hD : D ≤ good t r M h0)
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ D) :
    let X : Scheme.{u} := pullback (f t) D.ι
    let z : ↥D.toScheme := ⟨Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k), hs⟩
    let marks : (Σ i, Marks i) → (D.toScheme ⟶ X) := q t r M D
    ∀ (U : (Σ i, Marks i) → X.Opens), (∀ a, marks a z ∈ U a) →
      ∃ (V : (Σ i, Marks i) → X.affineOpens) (δ : R),
        let E : (physicalSecondIsolatingBase R).Opens := PrimeSpectrum.basicOpen δ
        ∃ (hED : E ≤ D), r δ ≠ 0 ∧ IsAffineOpen E ∧
          (∀ a, (V a).val ≤ U a) ∧
          (∀ a, (⊤ : E.toScheme.Opens) ≤
            ((physicalSecondIsolatingBase R).homOfLE hED ≫ marks a) ⁻¹ᵁ (V a).val) ∧
          (∀ a b, a ≠ b → Disjoint ((V a).val : Set ↥X) (Set.range (marks b))) := by
  classical
  intro X z marks U hsel
  obtain ⟨V, W, hzW, hsub, hown, hmiss⟩ :=
    exists_original_second_center_isolations_inside_selected_open
      (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      t r M h0 D hD hs U hsel
  let s₀ : PrimeSpectrum R := Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k)
  let T : TopologicalSpace.Opens (PrimeSpectrum R) := D.ι ''ᵁ W
  have hsT : s₀ ∈ T := by
    change D.ι z ∈ D.ι ''ᵁ W
    exact (D.ι.apply_mem_image_iff).2 hzW
  obtain ⟨_, ⟨δ, rfl⟩, hsδ, hδT⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp
      (PrimeSpectrum.isBasis_basic_opens (R := R))) hsT
  let E : (physicalSecondIsolatingBase R).Opens := PrimeSpectrum.basicOpen δ
  have hET : E ≤ D.ι ''ᵁ W := hδT
  have hED : E ≤ D := hET.trans (D.ι_image_le W)
  have hpoint : s₀ = PrimeSpectrum.comap r (⊥ : PrimeSpectrum k) :=
    Spec.map_apply (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k)
  have hsδ' : PrimeSpectrum.comap r (⊥ : PrimeSpectrum k) ∈ PrimeSpectrum.basicOpen δ := by
    rw [← hpoint]
    exact hsδ
  have hδ : r δ ≠ 0 := by
    have hne := (PrimeSpectrum.mem_basicOpen δ (PrimeSpectrum.comap r (⊥ : PrimeSpectrum k))).1 hsδ'
    change r δ ∉ (⊥ : Ideal k) at hne
    exact fun he => hne (Ideal.mem_bot.mpr he)
  have hAff : IsAffineOpen E := IsAffineOpen.Spec_basicOpen (R := CommRingCat.of R) δ
  let γ : E.toScheme ⟶ D.toScheme := (physicalSecondIsolatingBase R).homOfLE hED
  have hi : γ ≫ D.ι = E.ι := Scheme.homOfLE_ι (physicalSecondIsolatingBase R) hED
  refine ⟨V, δ, hED, hδ, hAff, hsub, ?_, hmiss⟩
  intro a y _
  change marks a (γ y) ∈ (V a).val
  have hy : E.ι y ∈ E := y.2
  have hyT : E.ι y ∈ D.ι ''ᵁ W := hET hy
  have hγy : D.ι (γ y) = E.ι y := by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun (arrow : E.toScheme ⟶ physicalSecondIsolatingBase R) => arrow y) hi
  have hyT' : D.ι (γ y) ∈ D.ι ''ᵁ W := by
    rw [hγy]
    exact hyT
  have hyW : γ y ∈ W := (D.ι.apply_mem_image_iff).1 hyT'
  exact hown a hyW

end
end BiranII.OriginalFirstPhysicalSecondSelectedPrincipalBase
