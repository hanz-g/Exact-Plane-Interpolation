import BiranIIOriginalFirstPlaneCoordinateWitness
import BiranIINativeRegularReesGraphPivotTransport
import BiranIIOriginalFirstPhysicalRosterEntry

/-! Entire original E_i, before the attaching line: original D0 fibre and the full
global vertical weighted module via the same original exceptional projective map. -/
namespace BiranII.OriginalEntryCanonicalPlaneResidueRatio
open BiranII.OriginalFirstPrebaseAttachingD0
open BiranII.OriginalFirstGlobalWeightedModuleOnChart
open BiranII.OriginalFirstPrebaseAttachingTwist
open BiranII.OriginalFirstPrebaseAttachingTwist BiranII.OriginalFirstPrebaseAttachingD0
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstPrebaseAttachingProjectiveLine BiranII.OriginalAttachingNativeTwistingIso
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))
local notation "Gri" i:arg => (grade (Jb i))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstStandardReesZeroFibre
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter

open BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.OriginalFirstPrebaseExceptionalFibreNativeOpen

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)

open BiranII.OriginalFirstPrebaseExceptionalOwnMarkedRees
open BiranII.NativeReesHomogeneousCoordinates
attribute [local instance] MvPolynomial.gradedAlgebra



open BiranII.OriginalFirstPrebaseNativeExceptionalFullIdeal
open BiranII.NativeReesProjectiveAwayReadback
open HomogeneousLocalization


open BiranII.OriginalFirstPrebaseExceptionalProjectiveChartSquare
open BiranII.OriginalFirstPrebaseStrictSurfaceOnNativeAxis
open BiranII.OriginalFirstPrebaseSelectedAxisMembership
open BiranII.OriginalFirstNativeReesOverlapRatios
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.ProjectiveLabelledHyperplaneAway
open BiranII.ProjectiveLabelledHyperplaneAwayKernel BiranII.ProjectiveLabelledHyperplaneIdeal


open BiranII.OriginalFirstPrebaseAttachingHyperplaneOnAxis BiranII.OriginalFirstPrebaseAttachingHyperplaneOnTau
open BiranII.OriginalFirstPrebaseExceptionalThreeChartCover
open BiranII.FiniteIdealSheafOpenCover


open BiranII.OriginalFirstPrebaseAttachingHyperplaneIdeal
open BiranII.OriginalFirstPrebaseExceptionalProjectiveIso
open BiranII.OriginalFirstPrebaseExceptionalProjectiveOverGround
open BiranII.ProjectiveLabelledHyperplaneClosed

open BiranII.OriginalAttachingNativeTwistingIso

open BiranII.OriginalFirstPrebaseWeightedVerticalFramedOpen
open BiranII.OriginalFirstPlaneCoordinateWitness
open BiranII.NativeRegularReesGraphPivotTransport
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstGluedGraphArrow

variable {R : Type u} [CommRing R] [Algebra k R]
local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (owns := owns))

open BiranII.OriginalFirstReesGraphTauLift

theorem actual_original_entry_canonical_plane_residue_ratio
    (i : ι) (t : R) (r : R →+* k) (M : Entry i t r)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (dir : Fin 2 → k)
    (hAxes : ∀ j, ∃ b : R,
      M.graph (Polynomial.C (coord (MvPolynomial.X j))) = M.graph Polynomial.X * b ∧ r b = dir j)
    (eP : pullback uY (p i) ≅ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (hCanon : OriginalFirstPlaneCoordinates
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i coord hKer eP)
    (s : Spec (CommRingCat.of k) ⟶ pullback uY (p i)) :
    let hxτ : (Polynomial.X : Polynomial (A i)) ∈ Jb i :=
      actual_first_center_chart_tau_mem (v := v i) (π := π) (hv := hv i) (I := I)
        (p := p) (hbase := hbase) (i := i) (avoid := avoid i) (hI := hI) (hp := owns i)
    s ≫ emb i = Spec.map (CommRingCat.ofHom r) ≫
      originalFirstGluedGraphArrow (π := π) (A := A) (v := v) (hv := hv)
        (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
        i M.graph hxτ M.centerImage M.regular →
    let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    ∃ φ : Away GP (MvPolynomial.X none) →+* k,
      s ≫ eP.hom = Spec.map (CommRingCat.ofHom φ) ≫
        Proj.awayι GP (MvPolynomial.X none)
          (MvPolynomial.X_mem_homogeneousSubmodule none) Nat.one_pos ∧
      (∀ j : Fin 2, φ (TauCeti.MvPolynomial.awayXRatio (R := k) none (some j)) = dir j) ∧
      (∀ z : k, φ (algebraMap k (Away GP (MvPolynomial.X none)) z) = z) := by
  intro hxτ hSame GP
  let P := MvPolynomial (Option (Fin 2)) k
  let S := Polynomial (A i)
  let F : P →+* S := originalFirstPrebaseCoordinateCoeff coord
  let x : Option (Fin 2) → S := fun a => F (MvPolynomial.X a)
  have hJ : Ideal.span (Set.range x) = Jb i :=
    BiranII.OriginalFirstPrebaseThreeChartCover.actual_original_first_prebase_three_generators
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i)
      (I := I) (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
  let hx : ∀ a, x a ∈ Jb i := fun a => hJ ▸ Ideal.subset_span ⟨a,rfl⟩
  have hparam : x none = Polynomial.X :=
    actual_original_first_prebase_coordinate_parameter coord
  have haxis (j : Fin 2) : x (some j) = Polynomial.C (coord (MvPolynomial.X j)) :=
    actual_original_first_prebase_coordinate_axis coord j
  have hm : (Jb i).map M.graph = Ideal.span ({M.graph (x none)} : Set R) := by
    rw [hparam]
    exact M.centerImage
  have hr : IsLeftRegular (M.graph (x none)) := by
    rw [hparam]
    exact M.regular
  let _ : Algebra S R := M.graph.toAlgebra
  let N := Away (Gri i) (monomialDegreeOne (hx none))
  let e : N →ₐ[S] R := nativeRegularReesGraphLift M.graph (Jb i) (x none) (hx none) hm hr
  let ψ : Away GP (MvPolynomial.X none) →+* N :=
    nativeReesProjectiveAwayMap (algebraMap k S) (Jb i) x hx none
  let φ : Away GP (MvPolynomial.X none) →+* k := r.comp (e.toRingHom.comp ψ)
  let g : Proj (Gri i) ⟶ Proj GP :=
    nativeReesProjectiveCoordinates (algebraMap k S) (Jb i) x hx hJ
  unfold OriginalFirstPlaneCoordinates at hCanon
  obtain ⟨b,hb,hP⟩ := hCanon
  change eP.hom = b ≫ g at hP
  let _ : IsOpenImmersion (leg i) :=
    actual_original_first_prebase_own_marked_leg_open
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i
  let jN : Spec (CommRingCat.of N) ⟶ Proj (Gri i) :=
    Proj.awayι (Gri i) (monomialDegreeOne (hx none))
      (monomialDegreeOne_mem_grade (hx none)) Nat.one_pos
  let arm := nativeRegularReesGraphArrow M.graph (Jb i) (x none) (hx none) hm hr
  have hArm : arm = originalFirstGraphTauArrow (v := v i) (π := π) (hv := hv i) (I := I)
      M.graph hxτ M.centerImage M.regular :=
    (actual_native_regular_rees_graph_pivot_transport M.graph (Jb i) hparam (hx none) hxτ
      hm M.centerImage hr M.regular).trans rfl
  let L : Proj (Gri i) ⟶ Zb := leg i
  let _ : IsOpenImmersion L := inferInstanceAs (IsOpenImmersion (leg i))
  have hL : b ≫ L = emb i := hb
  have hGraph : arm ≫ L =
      originalFirstGluedGraphArrow (π := π) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
        i M.graph hxτ M.centerImage M.regular :=
    (congrArg (fun a : Spec (CommRingCat.of R) ⟶ Proj (Gri i) => a ≫ L) hArm).trans rfl
  have hB : s ≫ b = Spec.map (CommRingCat.ofHom r) ≫ arm := by
    apply (cancel_mono L).mp
    exact (Category.assoc s b L).trans
      ((congrArg (s ≫ ·) hL).trans (hSame.trans
        ((congrArg (Spec.map (CommRingCat.ofHom r) ≫ ·) hGraph.symm).trans
          (Category.assoc (Spec.map (CommRingCat.ofHom r)) arm L).symm)))
  have hChart : jN ≫ g = Spec.map (CommRingCat.ofHom ψ) ≫
      Proj.awayι GP (MvPolynomial.X none) (MvPolynomial.X_mem_homogeneousSubmodule none) Nat.one_pos :=
    native_rees_projective_away_map_square (algebraMap k S) (Jb i) x hx hJ none
  have hRes (z : k) : r (algebraMap k R z) = z := by
    have h := RingHom.congr_fun M.labelReadback (algebraMap k (A i) z)
    change r (M.graph (Polynomial.C (algebraMap k (A i) z))) = (ρi i) (algebraMap k (A i) z) at h
    rw [M.scalars, (ρi i).commutes] at h
    exact h
  refine ⟨φ,?_,?_,?_⟩
  · rw [hP,← Category.assoc,hB]
    change (Spec.map (CommRingCat.ofHom r) ≫ (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ jN)) ≫ g = _
    rw [Category.assoc,Category.assoc,hChart]
    simp only [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  · intro j
    change r (e (ψ (TauCeti.MvPolynomial.awayXRatio (R := k) none (some j)))) = dir j
    rw [show ψ (TauCeti.MvPolynomial.awayXRatio (R := k) none (some j)) =
      firstNativeReesRatio (Jb i) (hx none) (hx (some j)) from
        native_rees_projective_away_map_ratio (algebraMap k S) (Jb i) x hx none (some j)]
    obtain ⟨b₀,hb₀,hr₀⟩ := hAxes j
    have hz : M.graph (x (some j)) = M.graph (x none) * b₀ := by
      rw [haxis,hparam]
      exact hb₀
    have hEval : e (firstNativeReesRatio (Jb i) (hx none) (hx (some j))) = b₀ :=
      actual_native_regular_rees_graph_lift_ratio M.graph (Jb i) (x none) (x (some j))
        (hx none) (hx (some j)) hm hr b₀ hz
    exact (congrArg r hEval).trans hr₀
  · intro z
    change r (e (ψ (algebraMap k (Away GP (MvPolynomial.X none)) z))) = z
    have hh := native_rees_projective_away_map_scalar (algebraMap k S) (Jb i) x hx none z
    change ψ (algebraMap k (Away GP (MvPolynomial.X none)) z) =
      algebraMap S N (algebraMap k S z) at hh
    rw [hh,e.commutes]
    change r (M.graph (Polynomial.C (algebraMap k (A i) z))) = z
    exact (congrArg r (M.scalars z)).trans (hRes z)

end
end BiranII.OriginalEntryCanonicalPlaneResidueRatio
