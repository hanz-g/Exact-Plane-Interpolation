import BiranIIActualFixedOuterMinimumSequenceRankReadback
import BiranIIActualOriginalDisjointOuterHZeroPlaneDim
import BiranIIActualOriginalDisjointOuterNativeNefAt
import BiranIIActualOriginalFixedAndMinimumSubquadraticIffNativeComponentNef
import BiranIIJointFramedRoster
import BiranIIJointSignedDefects


/-! The exact fixed-chart form of original Corollary 4.7. Separate
the large dependent native conclusion from the construction of
one chart family. All geometry, native source maps, exact B(k)
and literal original nef tests are identical to the final original
statement; the common chart variables are fixed during elaboration. -/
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
universe u

open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalNativeTauTensorForward
open BiranII.OriginalPointedCoordinateGraph BiranII.OriginalFirstPrebaseSurfaceZeroSection
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstRelativeProperEtale EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.OriginalFirstPrebaseStrictWeightedGroundSections
open LinearMap Module Filter Topology
open BiranII.OriginalFirstPrebaseFixedGeometricOuterDirectionSelection
open BiranII.OriginalFirstPrebaseFixedOuterRoster BiranII.OriginalFirstPlaneCoordinateWitness
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.NativeCentralFixedOuterLayerMap
open BiranII.NativeSelectedMarkedDirectionCorner AlgebraicGeometry.Scheme.Modules
open BiranII.NativeMatrixMovedMatchingMinimum BiranII.NativeProjectiveMatchingBigChart
open BiranII.NativeMatrixMovedTraceInvariants BiranII.NativeTopJetTraceDefects
open BiranII.NativeProjectiveMatrixMatching BiranII.NativeMatrixMovedJetRows
open BiranII.JointOrdinary
open TauCeti.AlgebraicGeometry
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.OriginalLabelledPointDisjointness
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.OriginalFiniteTwoStageRealIntersection
open scoped BigOperators
attribute [local instance 2100] Field.toCommRing
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxRecDepth 4096


def originalCorollaryFourSevenFixedChartConclusion
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {Ret ι : Type u} [Fintype Ret] [Fintype ι] [DecidableEq ι]
    {J : ι → Type u} (F : ∀ i, Finset (J i)) [∀ i, Nonempty (F i)]
    (s₁ : ι → ℕ) (e : ∀ i, Fin (s₁ i) ≃ F i)
    {s : ℕ} (σ : Ret ⊕ ι ≃ Fin s)
    (P : Ret ⊕ ι → k × k) (P₀ : ∀ i, J i → k × k)
    (R : ℕ → ℝ) (d : ℕ → ℕ) (a : ℕ → Ret → ℕ)
    (n : ℕ → ∀ i,J i → ℕ) (weight : ℕ → ι → ℕ)
    (u₀ : Ret → ℝ) (u₁ : ∀ i, F i → ℝ)
    (q : ι → (Spec (.of k) ⟶
      (originalFiniteProjectiveCenter (fun i : Ret => P (.inl i))).blowup))
    (hbase : ∀ i, q i ≫ originalGlobalFirstGround (fun j : Ret => P (.inl j)) =
      𝟙 (Spec (.of k)))
    (AC : ι → CommRingCat.{u}) [∀ i, Algebra k (AC i)]
    (v : ∀ i, Spec (AC i) ⟶
      (originalFiniteProjectiveCenter (fun j : Ret => P (.inl j))).blowup)
    (hv : ∀ i, v i ≫ originalGlobalFirstGround (fun j : Ret => P (.inl j)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (AC i))))
    [∀ i, IsOpenImmersion (v i)]
    (owns : ∀ i, Set.range (q i) ⊆ Set.range (v i))
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] AC i)
    (avoid : ∀ i l : ι, l ≠ i → Disjoint (Set.range (v i)) (Set.range (q l)))
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := q i) (π := originalGlobalFirstGround (fun j : Ret => P (.inl j)))
      (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j))) : Prop :=
    let p₀ : Ret → k × k := fun i => P (.inl i)
    let pF : Fin s → k × k := P ∘ σ.symm
    let I₀ := originalFiniteProjectiveCenter p₀
    let Y := I₀.blowup
    let π := originalGlobalFirstGround p₀
    let D₀ (t : ℕ) := originalFiniteProjectiveWeightedLine p₀ (a t) (d t : ℤ)
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let I : (pullback π (originalParameterProjection k)).IdealSheafData := ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := q) (hbase := hbase) i).ker
    let Wb := originalAbsoluteFirstCenterOffSupport (π := π) I
    let Zb := originalFirstGluedRees (π := π) (A := fun i => AC i) (v := v) (hv := hv) (I := I)
      (p := q) (hbase := hbase) (hI := rfl) (avoid := avoid) (owns := owns)
    let proj := originalFirstGluedToProduct (π := π) (A := fun i => AC i) (v := v) (hv := hv) (I := I)
      (p := q) (hbase := hbase) (hI := rfl) (avoid := avoid) (owns := owns)
    let Pu := originalGluedFirstToParameter (π := π) (A := fun i => AC i) (v := v) (hv := hv) (I := I)
      (p := q) (hbase := hbase) (hI := rfl) (avoid := avoid) (owns := owns)
    let z₀ := parameterZero (k := k)
    let m₀ := pullback.fst Pu z₀
    let uY := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := fun i => AC i) (v := v)
      (hv := hv) (I := I) (p := q) (hbase := hbase) (hI := rfl) (avoid := avoid) (owns := owns)
    let sY := originalFirstPrebaseSurfaceZeroSection π
    let emb (i : ι) := pullback.fst uY (q i) ≫ m₀
    let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
    let sB : Finset ι := Finset.univ
    let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let PPlane : Scheme.{u} := Proj GP
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let Jstr : (Zb).IdealSheafData := (U.ι ≫ m₀).ker
    let Jreal (i : ι) := Jstr.comap (emb i)
    let j : (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingLine k) ⟶ PPlane :=
      projectiveLabelledHyperplane (k := k) (none : Option (Fin 2))
    let Jw (t : ℕ) : (Zb).IdealSheafData :=
      ∏ b ∈ sB, ((originalSurfaceZeroRosterMark (π := π) (p := q) (hbase := hbase) b).ker.comap proj) ^ weight t b
    let toY : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
    let base (i : ι) := (Jreal i).subschemeι ≫ pullback.snd uY (q i)
    let Mpre (t : ℕ) : Jstr.subscheme.Modules := siteTensor
      ((Scheme.Modules.pullback (Jstr.subschemeι ≫ toY)).obj (D₀ t))
      ((Scheme.Modules.pullback Jstr.subschemeι).obj (Jw t).sheaf)
    let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := ⟨(Jstr.subschemeι ≫ toY) ≫ π⟩
    let H (t : ℕ) := outerOnY π q (D₀ t) (weight t)
    let c (t : ℕ) (i : ι) : ℤ := (codim (range (selectedMovedTrace F (n t) P₀ (weight t) i)) : ℤ)
    let β (t : ℕ) (i : ι) : ℕ := finrank k (ker
      (atSites (fun z : F i => n t i z.val) (fun z : F i => P₀ i z.val) (weight t i)))
    let γ (t : ℕ) (i : ι) : ℕ := finrank k (Targets k (fun z : F i => n t i z.val) ⧸ range
      (atSites (fun z : F i => n t i z.val) (fun z : F i => P₀ i z.val) (weight t i+1)))
    let aDef (t : ℕ) (i : ι) : ℤ := (jetLength (fun z : F i => n t i z.val) : ℤ) - tri (weight t i)
    ∃ uCorner : ℕ → ℤ, (∀ t, maximumAt (corner (H t) (c t)) (uCorner t)) ∧
    let bnd (t : ℕ) := uCorner t + ∑ i,(β t i : ℤ)
    (∀ t, maximumAt (defects (H t) (aDef t) (fun i => β t i) (fun i => γ t i)) (bnd t)) ∧
    ∃ (r : ∀ (_t : ℕ) i, (Jreal i).subscheme ⟶ Jstr.subscheme)
      (eP : ∀ (_t : ℕ) i, pullback uY (q i) ≅ PPlane)
      (eR : ∀ (_t : ℕ) i, (Jreal i).subscheme ≅ (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingLine k))
      (eTrace : ∀ (t : ℕ) i, (Scheme.Modules.pullback (r t i)).obj (Mpre t) ≅
        (Scheme.Modules.pullback (eR t i).hom).obj (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingTwist k (weight t i : ℤ)))
      (hGeom : ∀ (t : ℕ) i,
        IsPullback (Jreal i).subschemeι (r t i) (emb i) Jstr.subschemeι ∧
        r t i ≫ (Jstr.subschemeι ≫ toY) = base i ≫ q i ∧
        OriginalFirstPlaneCoordinates
          (π := π) (A := fun i => AC i) (v := v) (hv := hv) (I := I) (p := q) (hbase := hbase)
          (hI := rfl) (avoid := avoid) (owns := owns) i (coord i) (hKer i) (eP t i) ∧
        (eP t i).hom ≫ Proj.toSpecCoeff (R := k) GP = pullback.snd uY (q i) ∧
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
      (∀ t, Module.finrank k Γ(Mpre t,⊤) =
        planeDim (fun z => Sum.elim (a t) (weight t) (σ.symm z)) pF (d t+1)) ∧
      (∀ t T, outerCount (rFixed t) T = H t T) ∧
      (∀ t, projectedMinimum F (n t) P₀ (weight t) (rFixed t) (bnd t)) ∧
      ∀ g : ∀ t i, Layer k (weight t i) ≃ₗ[k] Layer k (weight t i),
        let lam (i : ι) := Real.sqrt (∑ z,u₁ i z^2)
        let vInner (i : ι) (z : Fin (s₁ i)) := u₁ i (e i z)/lam i
        let x (t : ℕ) (i : ι) := Real.sqrt (∑ z : F i,(n t i z.val : ℝ)^2)
        let Good := (∀ i, Tendsto (fun t => ((weight t i : ℝ)-x t i)/R t) atTop (𝓝 0)) ∧
          originalTwoStageNativeNefAt p₀ q u₀ lam ∧
          ∀ i, originalOrdinaryNativeNefAt (fun z : Fin (s₁ i) => P₀ i (e i z).val) (vInner i)
        let M (t : ℕ) := fixedSeamDimension (weight t) (fun i (z : F i) => n t i z.val)
          (fun i (z : F i) => P₀ i z.val) (rFixed t) (g t)
        (Tendsto (fun t => (M t : ℝ)/(R t)^2) atTop (𝓝 0) ↔ Good) ∧
        (Tendsto (fun t => (bnd t : ℝ)/(R t)^2) atTop (𝓝 0) ↔ Good)

theorem actual_original_corollary_four_seven_fixed_chart
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {Ret ι : Type u} [Fintype Ret] [Fintype ι] [DecidableEq ι]
    {J : ι → Type u} (F : ∀ i, Finset (J i)) [∀ i, Nonempty (F i)]
    (s₁ : ι → ℕ) (e : ∀ i, Fin (s₁ i) ≃ F i)
    {s : ℕ} (σ : Ret ⊕ ι ≃ Fin s)
    (P : Ret ⊕ ι → k × k) (hP : Function.Injective P)
    (P₀ : ∀ i, J i → k × k) (hInner : ∀ i, Function.Injective (P₀ i))
    (R : ℕ → ℝ) (d : ℕ → ℕ) (a : ℕ → Ret → ℕ)
    (n : ℕ → ∀ i,J i → ℕ) (weight : ℕ → ι → ℕ)
    (u₀ : Ret → ℝ) (u₁ : ∀ i, F i → ℝ)
    (_hNorm : ∀ t, R t = Real.sqrt ((∑ i,(a t i : ℝ)^2) +
      ∑ i,∑ j : F i,(n t i j.val : ℝ)^2))
    (hR : Tendsto R atTop atTop)
    (hd : Tendsto (fun t => (d t : ℝ)/R t) atTop (𝓝 1))
    (ha : ∀ i, Tendsto (fun t => (a t i : ℝ)/R t) atTop (𝓝 (u₀ i)))
    (hn : ∀ i (j : F i), Tendsto (fun t => (n t i j.val : ℝ)/R t) atTop (𝓝 (u₁ i j)))
    (_hu₀ : ∀ i, 0 < u₀ i) (hu₁ : ∀ i j, 0 < u₁ i j)
    (hUnit : (∑ i,u₀ i^2) + (∑ i,∑ j,u₁ i j^2) = 1)
    (q : ι → (Spec (.of k) ⟶
      (originalFiniteProjectiveCenter (fun i : Ret => P (.inl i))).blowup))
    (hqLift : ∀ i, q i ≫ (originalFiniteProjectiveCenter
      (fun j : Ret => P (.inl j))).blowupToBase = originalPointX₀ (P (.inr i)).1 (P (.inr i)).2)
    (hbase : ∀ i, q i ≫ originalGlobalFirstGround (fun j : Ret => P (.inl j)) =
      𝟙 (Spec (.of k)))
    (AC : ι → CommRingCat.{u}) [∀ i, Algebra k (AC i)]
    (v : ∀ i, Spec (AC i) ⟶
      (originalFiniteProjectiveCenter (fun j : Ret => P (.inl j))).blowup)
    (hv : ∀ i, v i ≫ originalGlobalFirstGround (fun j : Ret => P (.inl j)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (AC i))))
    [∀ i, IsOpenImmersion (v i)]
    (owns : ∀ i, Set.range (q i) ⊆ Set.range (v i))
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] AC i)
    (avoid : ∀ i l : ι, l ≠ i → Disjoint (Set.range (v i)) (Set.range (q l)))
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := q i) (π := originalGlobalFirstGround (fun j : Ret => P (.inl j)))
      (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    (hEt : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))) :
    originalCorollaryFourSevenFixedChartConclusion F s₁ e σ P P₀ R d a n weight u₀ u₁
      q hbase AC v hv owns coord avoid hKer := by
  classical
  unfold originalCorollaryFourSevenFixedChartConclusion
  intro p₀ pF I₀ Y π D₀ overY I Wb Zb proj Pu z₀ m₀ uY sY emb infK sB GP PPlane U Jstr Jreal j Jw toY base Mpre overJ
    H c β γ aDef
  let _ : Infinite k := infK
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := overJ
  let _ : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom)) := hEt
  let π₀ := Proj.toSpecCoeff (grade k)
  have hp₀ : Function.Injective p₀ := fun _ _ h => Sum.inl.inj (hP h)
  have hpF : Function.Injective pF := hP.comp σ.symm.injective
  have hDistinct : Function.Injective (fun i => q i (⊥ : PrimeSpectrum k)) := by
    intro i j h
    let z : ↥(Spec (.of k)) := (⊥ : PrimeSpectrum k)
    have hi : I₀.blowupToBase (q i z) = originalPointX₀ (P (.inr i)).1 (P (.inr i)).2 z :=
      (Scheme.Hom.comp_apply (q i) I₀.blowupToBase z).symm.trans
        (congrArg (fun f : Spec (.of k) ⟶ originalPlane k => f z) (hqLift i))
    have hj : I₀.blowupToBase (q j z) = originalPointX₀ (P (.inr j)).1 (P (.inr j)).2 z :=
      (Scheme.Hom.comp_apply (q j) I₀.blowupToBase z).symm.trans
        (congrArg (fun f : Spec (.of k) ⟶ originalPlane k => f z) (hqLift j))
    have he := hi.symm.trans ((congrArg (fun x : Y => I₀.blowupToBase x) h).trans hj)
    exact Sum.inr.inj (hP (original_point_eq_forces_coordinates
      (P (.inr i)).1 (P (.inr i)).2 (P (.inr j)).1 (P (.inr j)).2 z z he))
  have hGeomY := actual_original_finite_first_geometry p₀ hp₀
  let _ : IsIntegral Y := hGeomY.1
  let _ : IsProper π := hGeomY.2.1
  let _ : SmoothOfRelativeDimension 2 π := hGeomY.2.2
  let _ : IsSeparated π := inferInstance
  have hFrames (t : ℕ) :
      HasNativeCofinalFrames (D₀ t) ∧ Module.Finite k Γ(D₀ t,⊤) :=
    actual_original_finite_projective_weighted_line_frames_and_finite p₀ hp₀ (a t) (d t : ℤ)
  have hBestExists (t : ℕ) : ∃ u : ℤ, bestCorner (H t) (c t) Finset.univ ∅ u := by
    obtain ⟨T,_,hT⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset ι))
      (corner (H t) (c t)) Finset.univ_nonempty
    exact ⟨corner (H t) (c t) T,best_iff.mpr ⟨fun S => hT S (Finset.mem_univ S),T,rfl⟩⟩
  choose uCorner hu using hBestExists
  refine ⟨uCorner,fun t => best_iff.mp (hu t),?_⟩
  intro bnd
  have hDefMax (t : ℕ) :
      maximumAt (defects (H t) (aDef t) (fun i => β t i) (fun i => γ t i)) (bnd t) :=
    maximum_of_original_signed_defects F (n t) P₀ (weight t) (H t) (uCorner t) (hu t)
  refine ⟨hDefMax,?_⟩
  have hActual (t : ℕ) : fixedOuterMinimum π q hbase (fun i => AC i) v hv I rfl avoid owns
      coord hKer (D₀ t) (weight t) F (n t) P₀ (bnd t) :=
    geometric_minimum_of_corner π q hbase (fun i => AC i) v hv I rfl avoid owns
      hGeomY.2.1 coord hKer (D₀ t) (weight t) F (n t) P₀ hInner
      (hFrames t).1 (hFrames t).2 (uCorner t) (hu t)
  obtain ⟨hCart₁,hCart₂,hCartP,_hIntX,_hNoethX,_hProjX,_hFactX,_hDimX,
      _hIntZ,_hNoethZ,_hProjZ,_hFactZ,_hDimZ,_hNefRaw⟩ :=
    actual_original_disjoint_outer_real_nef_iff P hP σ q hqLift hbase hDistinct
  let rk (t : ℕ) := planeDim (fun z => Sum.elim (a t) (weight t) (σ.symm z)) pF (d t+1)
  have hRead (t : ℕ) : outerOnY π q (D₀ t) (weight t) ∅ = (rk t : ℤ) :=
    actual_original_disjoint_outer_hZero_planeDim
      P hP σ q hqLift hCart₁ hCartP hCart₂ (d t) (a t) (weight t)
  obtain ⟨r,eP,eR,eTrace,hGeom,hFin,hRank,hOuter,hMinimum⟩ :=
    actual_fixedOuterMinimum_sequence_rank_readback π q hbase (fun i => AC i) v hv I rfl avoid owns
      coord hKer D₀ weight F n P₀ bnd rk hActual hRead
  refine ⟨r,eP,eR,eTrace,hGeom,hFin,?_⟩
  intro finAll rFixed
  let _ : ∀ t, Module.Finite k Γ(Mpre t,⊤) := finAll
  have hRank' (t : ℕ) : Module.finrank k Γ(Mpre t,⊤) = rk t := hRank t
  have hOuter' (t : ℕ) (T : Finset ι) : outerCount (rFixed t) T = H t T := hOuter t T
  have hMin' (t : ℕ) : projectedMinimum F (n t) P₀ (weight t) (rFixed t) (bnd t) :=
    hMinimum t
  refine ⟨hRank',hOuter',hMin',?_⟩
  intro g lam vInner x Good _M
  let V (t : ℕ) : Type u := Γ(Mpre t,⊤)
  let _ : ∀ t, AddCommGroup (V t) := fun t => inferInstanceAs (AddCommGroup (Γ(Mpre t,⊤)))
  let _ : ∀ t, Module k (V t) := fun t => inferInstanceAs (Module k (Γ(Mpre t,⊤)))
  let _ : ∀ t, FiniteDimensional k (V t) := finAll
  have hCrit := actual_original_fixed_and_minimum_subquadratic_iff_native_component_nef
    F s₁ e σ pF hpF P₀ (fun i => (hInner i).comp Subtype.val_injective)
    R d a n weight u₀ u₁ hR hd ha hn hu₁ hUnit V rFixed g bnd hMin' hRank'
  have hNative := actual_original_disjoint_outer_nativeNefAt_iff
    P hP σ q hqLift hbase hDistinct u₀ lam
  have hGood :
      ((∀ i, Tendsto (fun t => ((weight t i : ℝ)-x t i)/R t) atTop (𝓝 0)) ∧
        originalOrdinaryNativeNefAt pF (fun z => Sum.elim u₀ lam (σ.symm z)) ∧
        ∀ i, originalOrdinaryNativeNefAt (fun z : Fin (s₁ i) => P₀ i (e i z).val) (vInner i)) ↔ Good := by
    constructor
    · rintro ⟨hNear,hOut,hIn⟩
      exact ⟨hNear,hNative.mpr hOut,hIn⟩
    · rintro ⟨hNear,hOut,hIn⟩
      exact ⟨hNear,hNative.mp hOut,hIn⟩
  exact ⟨hCrit.1.trans hGood,hCrit.2.trans hGood⟩


end
end BiranII.JointGluing
