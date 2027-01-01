import BiranIIOriginalSecondPhysicalHorizontalWeightedTrace
import BiranIIOriginalSecondRelativeReesBlowupReadback
import BiranIIOriginalFirstPhysicalSecondOwnMarkCartesian
import BiranIIOriginalFirstGlobalWeightedModuleOnChart

/-! Actual entire horizontal weighted ideal on its true original marked second Rees chart. -/
namespace BiranII.OriginalSecondBaseWeightedMarkedIdeal
open BiranII.OriginalSecondPhysicalHorizontalOffSeam BiranII.OffSupportIdealModule
open BiranII.OriginalSecondCutStrictSurfaceIdentity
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




open BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalFirstPhysicalSecondOwnMarkSplit

open BiranII.OriginalFirstPhysicalSecondAffineRees

open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalAbsoluteFirstCenterOffSupportProj
open reesAlgebra


open BiranII.OriginalSecondOwnAffineReesOffCenterIso BiranII.OpenChartOffSupportSeam

open BiranII.OriginalSecondOwnAffineOffCenterCartesian
open BiranII.OriginalSecondRelativeGlueBase
open BiranII.SecondRelativeReesFixedDiagram

open BiranII.OriginalSecondRelativeReesPhysicalCharts
open BiranII.SecondRelativeReesFixedGluing
open BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalPointedCoordinateGraph

open BiranII.OriginalSecondRelativeReesBlowup
open BiranII.OriginalSecondCenterPhysicalParameterZeroMarks

open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.OriginalSecondRelativeReesPhysicalCutOffChart
open BiranII.OriginalSecondCenterPhysicalParameterZeroCover


open BiranII.OriginalFirstStrictSurfacePhysicalOffCenter
open BiranII.OriginalSecondRelativeReesPhysicalCutOffIso
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstPrebaseSurfaceZeroSection
open BiranII.OriginalAbsoluteFirstCenterCover

local notation "z₀" => (BiranII.OriginalPointedCoordinateGraph.parameterZero (k := k))

open BiranII.OriginalFirstPhysicalSecondOwnMarkCartesian
open BiranII.OriginalFirstPhysicalSecondOwnMarkKernel
open BiranII.OriginalFirstNativeExceptionalIdealSheaf

theorem actual_original_second_base_weighted_ideal_on_marked_affine
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = z₀)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    [DecidableEq (Σ i, Marks i)] (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ) :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    ∀ (V : X'.affineOpens) (a : Σ i, Marks i),
      let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := q t r M E
      ∀ (_hOwn : (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ V.val)
        (_hOther : ∀ b, b ≠ a → Disjoint (V.val : Set ↥X') (Set.range (qE b))),
      let J2 : Ideal Γ(X', V.val) := originalFirstPhysicalSecondAffineIdeal
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      let Jbase : X'.IdealSheafData := ∏ b ∈ s, ((qE b).ker) ^ weight b
      Jbase.comap V.property.fromSpec =
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J2))).ker ^
          (if a ∈ s then weight a else 0 : ℕ) := by
  classical
  intro S X₀ pX X' V a qE hOwn hOther J2 Jbase
  let B : CommRingCat.{u} := Γ(X', V.val)
  let inc : Spec B ⟶ X' := V.property.fromSpec
  let z := Spec.map ((qE a).appLE V.val ⊤ hOwn)
  have HH : IsPullback z E.toScheme.isoSpec.inv inc (qE a) :=
    actual_second_affine_own_mark_spec_cartesian
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M E V a hOwn
  let _ : IsClosedImmersion (qE a) := actual_original_first_physical_sigma_open_mark_closed
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E a
  have hz : z.ker = ((qE a).ker).comap inc := by
    rw [← HH.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
      Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  have hRing : J2 = RingHom.ker (((qE a).appLE V.val ⊤ hOwn).hom) :=
    actual_second_affine_own_mark_top_kernel
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V a hOther hOwn
  let zJ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J2))
  have hOwnKer : ((qE a).ker).comap inc = zJ.ker := by
    rw [← hz]
    change (Spec.map ((qE a).appLE V.val ⊤ hOwn)).ker =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J2))).ker
    rw [Scheme.Hom.ker_Spec_map, Scheme.Hom.ker_Spec_map]
    change _ = Scheme.IdealSheafData.ofIdealTop
      ((RingHom.ker (Ideal.Quotient.mk J2)).map (Scheme.ΓSpecIso B).inv.hom)
    rw [Ideal.mk_ker, hRing]
  have hFor (b : Σ i, Marks i) (hb : b ≠ a) : ((qE b).ker).comap inc = ⊤ := by
    let _ : IsClosedImmersion (qE b) := actual_original_first_physical_sigma_open_mark_closed
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E b
    apply (Scheme.IdealSheafData.support_eq_bot_iff (((qE b).ker).comap inc)).mp
    apply le_antisymm ?_ bot_le
    intro x hx
    rw [Scheme.IdealSheafData.support_comap] at hx
    change inc x ∈ ((qE b).ker.support : Set ↥X') at hx
    rw [Scheme.Hom.support_ker, (qE b).isClosedEmbedding.isClosed_range.closure_eq] at hx
    have hxV : inc x ∈ (V.val : Set ↥X') :=
      (congrArg (fun T : Set ↥X' => inc x ∈ T) V.property.range_fromSpec).mp ⟨x,rfl⟩
    exact ((Set.disjoint_left.mp (hOther b hb)) hxV hx).elim
  change (∏ b ∈ s, ((qE b).ker) ^ weight b).comap inc = _
  rw [Scheme.IdealSheafData.comap_prod]
  simp only [Scheme.IdealSheafData.comap_pow]
  by_cases ha : a ∈ s
  · rw [ite_eq_left ha,Finset.prod_eq_single a]
    · rw [hOwnKer]
    · intro b _ hb
      rw [hFor b hb]
      exact one_pow _
    · exact fun hn => False.elim (hn ha)
  · rw [ite_eq_right ha,pow_zero]
    apply Finset.prod_eq_one
    intro b hb
    rw [hFor b (fun h => ha (h ▸ hb))]
    exact one_pow _

end
end BiranII.OriginalSecondBaseWeightedMarkedIdeal
