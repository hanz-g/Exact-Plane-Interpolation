import BiranIIJointGeometricMinimum

/-! Actual sequence of fixed outer minimum witnesses. This is the
native dependent-choice step for Corollary 4.7: the outer source is
the actual weighted line on the same original strict Rees component,
and the arrows are the actual native attaching layer maps specified
by fixedOuterMinimum. Only the independently proved literal
outerOnY-at-empty-corner readback is used for the numerical rank.
No independent outer vector space or arbitrary rank premise. -/
namespace BiranII.JointGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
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
variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalNativeTauTensorForward
open BiranII.OriginalPointedCoordinateGraph BiranII.OriginalFirstPrebaseSurfaceZeroSection
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstRelativeProperEtale EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.OriginalFirstPrebaseStrictWeightedGroundSections
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
open LinearMap Module
local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)
local notation "mark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)


local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)
open BiranII.OriginalFirstPrebaseFixedGeometricOuterDirectionSelection
open BiranII.OriginalFirstPrebaseFixedOuterRoster BiranII.OriginalFirstPlaneCoordinateWitness
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.NativeCentralFixedOuterLayerMap
open BiranII.NativeSelectedMarkedDirectionCorner AlgebraicGeometry.Scheme.Modules
open BiranII.NativeMatrixMovedMatchingMinimum BiranII.NativeProjectiveMatchingBigChart
open BiranII.NativeMatrixMovedTraceInvariants BiranII.NativeTopJetTraceDefects
open BiranII.NativeProjectiveMatrixMatching BiranII.NativeMatrixMovedJetRows
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxRecDepth 4096
universe z

theorem actual_fixedOuterMinimum_sequence_rank_readback
    [IsAlgClosed k] [Fintype ι] [DecidableEq ι] [CharZero k]
    (coord : ∀ i, AxisPolynomial k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    (D₀ : ℕ → Y.Modules) (weight : ℕ → ι → ℕ)
    {Marks : ι → Type z} (F : ∀ i, Finset (Marks i))
    (n : ℕ → ∀ i, Marks i → ℕ) (P₀ : ∀ i, Marks i → k × k)
    (bnd : ℕ → ℤ) (rank : ℕ → ℕ)
    (hActual : ∀ t, fixedOuterMinimum π p hbase A v hv I hI avoid owns
      coord hKer (D₀ t) (weight t) F (n t) P₀ (bnd t))
    (hRead : ∀ t, outerOnY π p (D₀ t) (weight t) ∅ = (rank t : ℤ)) :
    let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
    let s : Finset ι := Finset.univ
    let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let PPlane : Scheme.{u} := Proj GP
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let Jstr : (Zb).IdealSheafData := (U.ι ≫ m₀).ker
    let Jreal (i : ι) := Jstr.comap (emb i)
    let j : (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingLine k) ⟶ PPlane := projectiveLabelledHyperplane (k := k) (none : Option (Fin 2))
    let Jw (t : ℕ) : (Zb).IdealSheafData := ∏ b ∈ s, ((mark b).ker.comap proj) ^ weight t b
    let toY : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
    let base (i : ι) := (Jreal i).subschemeι ≫ pullback.snd uY (p i)
    let Mpre (t : ℕ) : Jstr.subscheme.Modules := siteTensor
      ((Scheme.Modules.pullback (Jstr.subschemeι ≫ toY)).obj (D₀ t))
      ((Scheme.Modules.pullback Jstr.subschemeι).obj (Jw t).sheaf)
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := ⟨(Jstr.subschemeι ≫ toY) ≫ π⟩
    ∃ (r : ∀ (_t : ℕ) i, (Jreal i).subscheme ⟶ Jstr.subscheme)
      (eP : ∀ (_t : ℕ) i, pullback uY (p i) ≅ PPlane)
      (eR : ∀ (_t : ℕ) i, (Jreal i).subscheme ≅ (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingLine k))
      (eTrace : ∀ (t : ℕ) i, (Scheme.Modules.pullback (r t i)).obj (Mpre t) ≅
        (Scheme.Modules.pullback (eR t i).hom).obj (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingTwist k (weight t i : ℤ)))
      (hGeom : ∀ (t : ℕ) i,
        IsPullback (Jreal i).subschemeι (r t i) (emb i) Jstr.subschemeι ∧
        r t i ≫ (Jstr.subschemeι ≫ toY) = base i ≫ p i ∧
        OriginalFirstPlaneCoordinates
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i (coord i) (hKer i) (eP t i) ∧
        (eP t i).hom ≫ Proj.toSpecCoeff (R := k) GP = pullback.snd uY (p i) ∧
        IsPullback (Jreal i).subschemeι (eR t i).hom (eP t i).hom j ∧
        (eR t i).hom ≫ BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingGround k = base i)
      (hFin : ∀ t, Module.Finite k Γ((Mpre t),⊤)),
      let _ : ∀ t, Module.Finite k Γ((Mpre t),⊤) := hFin
      let rFixed (t : ℕ) (i : ι) : Γ((Mpre t),⊤) →ₗ[k] Layer k (weight t i) := by
        let _ : (Jreal i).subscheme.Over (Spec (CommRingCat.of k)) := ⟨base i⟩
        let _ : (r t i).IsOver (Spec (CommRingCat.of k)) := ⟨by
          change r t i ≫ (Jstr.subschemeι ≫ toY) ≫ π = base i
          rw [← Category.assoc, (hGeom t i).2.1, Category.assoc, hbase, Category.comp_id]⟩
        exact nativeFixedOldAttachingLayerMap k (r t i) (Mpre t) (weight t i) (eR t i)
          (hGeom t i).2.2.2.2.2 (eTrace t i)
      (∀ t, Module.finrank k Γ(Mpre t,⊤) = rank t) ∧
      (∀ t T, outerCount (rFixed t) T = outerOnY π p (D₀ t) (weight t) T) ∧
      ∀ t, projectedMinimum F (n t) P₀ (weight t) (rFixed t) (bnd t) := by
  classical
  intro infK s GP PPlane U Jstr Jreal j Jw toY base Mpre overY overJ
  let _ : Infinite k := infK
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := overJ
  have hSeq (t : ℕ) :
    ∃ (r : ∀ i, (Jreal i).subscheme ⟶ Jstr.subscheme)
      (eP : ∀ i, pullback uY (p i) ≅ PPlane)
      (eR : ∀ i, (Jreal i).subscheme ≅ (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingLine k))
      (eTrace : ∀ i, (Scheme.Modules.pullback (r i)).obj (Mpre t) ≅
        (Scheme.Modules.pullback (eR i).hom).obj (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingTwist k (weight t i : ℤ)))
      (hGeom : ∀ i,
        IsPullback (Jreal i).subschemeι (r i) (emb i) Jstr.subschemeι ∧
        r i ≫ (Jstr.subschemeι ≫ toY) = base i ≫ p i ∧
        OriginalFirstPlaneCoordinates
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i (coord i) (hKer i) (eP i) ∧
        (eP i).hom ≫ Proj.toSpecCoeff (R := k) GP = pullback.snd uY (p i) ∧
        IsPullback (Jreal i).subschemeι (eR i).hom (eP i).hom j ∧
        (eR i).hom ≫ BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingGround k = base i)
      (hFin : Module.Finite k Γ((Mpre t),⊤)),
      let _ : Module.Finite k Γ((Mpre t),⊤) := hFin
      let rFixed (i : ι) : Γ((Mpre t),⊤) →ₗ[k] Layer k (weight t i) := by
        let _ : (Jreal i).subscheme.Over (Spec (CommRingCat.of k)) := ⟨base i⟩
        let _ : (r i).IsOver (Spec (CommRingCat.of k)) := ⟨by
          change r i ≫ (Jstr.subschemeι ≫ toY) ≫ π = base i
          rw [← Category.assoc, (hGeom i).2.1, Category.assoc, hbase, Category.comp_id]⟩
        exact nativeFixedOldAttachingLayerMap k (r i) (Mpre t) (weight t i) (eR i)
          (hGeom i).2.2.2.2.2 (eTrace i)
      (∀ T, outerCount rFixed T = outerOnY π p (D₀ t) (weight t) T) ∧
      projectedMinimum F (n t) P₀ (weight t) rFixed (bnd t) := hActual t
  choose r eP eR eTrace hGeom hFin hTail using hSeq
  refine ⟨r,eP,eR,eTrace,hGeom,hFin,?_⟩
  intro finAll rFixed
  let _ : ∀ t, Module.Finite k Γ(Mpre t,⊤) := finAll
  have hOuter (t : ℕ) (T : Finset ι) :
      outerCount (rFixed t) T = outerOnY π p (D₀ t) (weight t) T :=
    (hTail t).1 T
  have hRank (t : ℕ) : Module.finrank k Γ(Mpre t,⊤) = rank t := by
    have hZero : outerCount (rFixed t) ∅ =
        (Module.finrank k Γ(Mpre t,⊤) : ℤ) := by
      unfold outerCount zerosOn
      rw [common_empty,finrank_top]
    exact Int.ofNat.inj (hZero.symm.trans ((hOuter t ∅).trans (hRead t)))
  exact ⟨hRank,hOuter,fun t => (hTail t).2⟩

end
end BiranII.JointGluing
