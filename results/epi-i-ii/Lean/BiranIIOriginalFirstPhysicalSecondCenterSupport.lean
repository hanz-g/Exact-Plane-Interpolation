import BiranIIOriginalFirstPhysicalSigmaGoodOpenCenter

/-! The support of the actual second-center ideal, not just a subset of the
common base or the set of specialized marks. -/
namespace BiranII.OriginalFirstPhysicalSecondCenterSupport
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

private abbrev physicalSecondTauSupportBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "f" t:arg => (pullback.snd Pu (mu t))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))


open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
local notation "B" t:arg D:arg => (pullback (f t) (Scheme.Opens.ι D))
local notation "J₂" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

private theorem finite_closed_section_ker_inf_support
    {T X : Scheme.{u}} {ν : Type w'} [Finite ν]
    (q₀ : ν → (T ⟶ X)) [∀ a, IsClosedImmersion (q₀ a)] :
    ((⨅ a, (q₀ a).ker : X.IdealSheafData).support : Set ↥X) = ⋃ a, Set.range (q₀ a) := by
  classical
  cases isEmpty_or_nonempty ν with
  | inl hν =>
    let _ : IsEmpty ν := hν
    simp
  | inr hν =>
    let _ : Nonempty ν := hν
    let K : ν → X.IdealSheafData := fun a => (q₀ a).ker
    let J : X.IdealSheafData := iInf K
    have hk (a : ν) : ((K a).support : Set ↥X) = Set.range (q₀ a) :=
      (Scheme.Hom.support_ker (q₀ a)).trans (q₀ a).isClosedEmbedding.isClosed_range.closure_eq
    ext x
    change x ∈ J.support ↔ x ∈ ⋃ a, Set.range (q₀ a)
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    let V : X.affineOpens := ⟨U, hU⟩
    have hxV : x ∈ V.val := hx
    have hz : X.zeroLocus (U := V.val) (J.ideal V) =
        ⋃ a, X.zeroLocus (U := V.val) ((K a).ideal V) := by
      change X.zeroLocus (U := V.val) ((iInf K).ideal V) = _
      rw [Scheme.IdealSheafData.ideal_iInf K, iInf_apply, Scheme.zeroLocus_iInf_of_nonempty]
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (I := J) hxV, hz]
    simp only [Set.mem_iUnion]
    refine exists_congr fun a => ?_
    exact (Scheme.IdealSheafData.mem_support_iff_of_mem (I := K a) hxV).symm.trans
      (Iff.of_eq (congrArg (fun P : Set ↥X => x ∈ P) (hk a)))

theorem actual_first_physical_second_center_support [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) (D : (physicalSecondTauSupportBase R).Opens) :
    ((J₂ t r M D).support : Set ↥(B t D)) = ⋃ b : Σ i, Marks i, Set.range (q t r M D b) := by
  let X : Scheme.{u} := B t D
  let q₀ : (Σ i, Marks i) → (D.toScheme ⟶ X) := q t r M D
  let _ : ∀ b, IsClosedImmersion (q₀ b) := by
    intro b
    exact actual_original_first_physical_sigma_open_mark_closed
      (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M h0 D b
  change ((⨅ b, (q₀ b).ker : X.IdealSheafData).support : Set ↥X) = ⋃ b, Set.range (q₀ b)
  exact finite_closed_section_ker_inf_support q₀

end
end BiranII.OriginalFirstPhysicalSecondCenterSupport
