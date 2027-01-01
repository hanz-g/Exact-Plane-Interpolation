import BiranIIActualOriginalCorollaryFourSeven

namespace BiranII.JointGluing.Literal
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


theorem literal_original_corollary_four_seven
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
    (hUnit : (∑ i,u₀ i^2) + (∑ i,∑ j,u₁ i j^2) = 1) :
    let p₀ : Ret → k × k := fun i => P (.inl i)
    let I₀ := originalFiniteProjectiveCenter p₀
    let Y := I₀.blowup
    let π := originalGlobalFirstGround p₀
    ∀ (q : ι → (Spec (.of k) ⟶ Y))
      (_hqLift : ∀ i, q i ≫ I₀.blowupToBase = originalPointX₀ (P (.inr i)).1 (P (.inr i)).2),
      ∃ (hbase : ∀ i, q i ≫ π = 𝟙 (Spec (.of k)))
        (AC : ι → CommRingCat.{u}) (alg : ∀ i, Algebra k (AC i)),
      let _ : ∀ i, Algebra k (AC i) := alg
      ∃ (v : ∀ i, Spec (AC i) ⟶ Y)
        (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (AC i))))
        (hOpen : ∀ i, IsOpenImmersion (v i)) (owns : ∀ i, Set.range (q i) ⊆ Set.range (v i)),
      let _ : ∀ i, IsOpenImmersion (v i) := hOpen
      ∃ (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] AC i)
        (avoid : ∀ i l : ι, l ≠ i → Disjoint (Set.range (v i)) (Set.range (q l)))
        (_hEt : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom)))
        (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
          (v := v i) (p := q i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
          Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j))),
      originalCorollaryFourSevenFixedChartConclusion F s₁ e σ P P₀ R d a n weight u₀ u₁
        q hbase AC v hv owns coord avoid hKer :=
  actual_original_corollary_four_seven F s₁ e σ P hP P₀ hInner R d a n weight u₀ u₁
    _hNorm hR hd ha hn _hu₀ hu₁ hUnit

end
end BiranII.JointGluing.Literal
