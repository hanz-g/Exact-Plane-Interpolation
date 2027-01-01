import EPIPaperISexticOriginalCobleDVRPlaneCut

/-! Exact compatibility of the two native D₊X₀ parameterizations under
coefficient reduction, and specialization of the same ten section arrows.
No closed-immersion/centre-image or first blow-up isomorphism is asserted. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme (parameterization affineToAway planeX₀ planeX₀_degree)
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.CriticalActualRelativeTenMarkCenter
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
local notation "R" => PowerSeries K
local notation "G" => originalCobleDVRPlaneGrading K
local notation "G₀" => EPIPaperI.ActualPlaneChartZero.grade K
local notation "s" => originalCobleDVRPlane_X₀ K
local notation "t" => planeX₀ K
local notation "ρ" => (PowerSeries.constantCoeff : R →+* K)
local notation "ρ₂" => MvPolynomial.map (σ := Fin 2) ρ
local notation "F" => originalCobleDVRPlaneGradedCut K
local notation "HomPoly" => MvPolynomial (Fin 3) R

private def relativeEvaluationX₀ : HomPoly →+* Plane K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.cases (1 : Plane K) (fun i : Fin 2 => MvPolynomial.X i))

private theorem coordinateEvaluations_reduce :
    (coordinateEvaluation K).comp (F).toRingHom = (ρ₂).comp (relativeEvaluationX₀ K) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    change coordinateEvaluation K (MvPolynomial.map (σ := Fin 3) ρ (MvPolynomial.C x)) =
      ρ₂ (relativeEvaluationX₀ K (MvPolynomial.C x))
    simp only [MvPolynomial.map_C, coordinateEvaluation, relativeEvaluationX₀,
      MvPolynomial.eval₂Hom_C]
  · intro j
    change coordinateEvaluation K (MvPolynomial.map (σ := Fin 3) ρ (MvPolynomial.X j)) =
      ρ₂ (relativeEvaluationX₀ K (MvPolynomial.X j))
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [MvPolynomial.map_X, coordinateEvaluation, relativeEvaluationX₀,
        MvPolynomial.eval₂Hom_X', Fin.cases_zero, map_one]
    · simp only [MvPolynomial.map_X, coordinateEvaluation, relativeEvaluationX₀,
        MvPolynomial.eval₂Hom_X', Fin.cases_succ]

private theorem relativeLift_reduce (h : IsUnit (relativeEvaluationX₀ K s)) :
    (ρ₂).comp (Away.lift G (relativeEvaluationX₀ K) h) =
      Away.lift G ((ρ₂).comp (relativeEvaluationX₀ K)) (IsUnit.map (ρ₂) h) :=
  RingHom.comp_homogeneousLocalizationAwayLift (𝒜 := G) (ρ₂) (relativeEvaluationX₀ K) h

private theorem liftCongrX₀ {f g : HomPoly →+* Poly₂ K} (e : f = g)
    (hf : IsUnit (f s)) (hg : IsUnit (g s)) : Away.lift G f hf = Away.lift G g hg := by
  subst g
  rfl

theorem originalCobleDVRPlaneCut_native_X₀_arrow :
    parameterization K ≫ originalCobleDVRPlaneCut K =
      Spec.map (CommRingCat.ofHom ρ₂) ≫ originalCobleDVRPlaneParameterization K := by
  have hs : F s = t := MvPolynomial.map_X ρ (0 : Fin 3)
  have hIr : HomogeneousIdeal.irrelevant G₀ ≤ (HomogeneousIdeal.irrelevant G).map F :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective F
      (MvPolynomial.map_surjective (σ := Fin 3) ρ PowerSeries.constantCoeff_surj)
  have hφt : IsUnit (coordinateEvaluation K t) :=
    (show coordinateEvaluation K t = 1 from MvPolynomial.eval₂Hom_X' _ _ _).symm ▸ isUnit_one
  have hφs : IsUnit (((coordinateEvaluation K).comp (F).toRingHom) s) := by
    change IsUnit (coordinateEvaluation K (F s))
    exact (congrArg (coordinateEvaluation K) hs).symm ▸ hφt
  have hR : IsUnit (relativeEvaluationX₀ K s) :=
    (show relativeEvaluationX₀ K s = 1 from MvPolynomial.eval₂Hom_X' _ _ _).symm ▸ isUnit_one
  let j := Proj.awayι G s (originalCobleDVRPlane_X₀_degree K) Nat.zero_lt_one
  have hRing : Away.lift G ((coordinateEvaluation K).comp (F).toRingHom) hφs =
      (ρ₂).comp (originalCobleDVRPlaneDehom K) :=
    (liftCongrX₀ K (coordinateEvaluations_reduce K) hφs (IsUnit.map (ρ₂) hR)).trans
      ((relativeLift_reduce K hR).symm)
  calc
    _ = Spec.map (CommRingCat.ofHom (Away.lift G₀ (coordinateEvaluation K) hφt)) ≫
        Proj.awayι G₀ t (planeX₀_degree K) Nat.zero_lt_one ≫ Proj.map F hIr :=
      Category.assoc _ _ _
    _ = Spec.map (CommRingCat.ofHom
        (Away.lift G ((coordinateEvaluation K).comp (F).toRingHom) hφs)) ≫ j :=
      Proj.SpecMap_awayLift_awayι_comp_map F hIr (originalCobleDVRPlane_X₀_degree K)
        Nat.zero_lt_one (planeX₀_degree K) hs (coordinateEvaluation K) hφt hφs
    _ = Spec.map (CommRingCat.ofHom ((ρ₂).comp (originalCobleDVRPlaneDehom K))) ≫ j :=
      congrArg (fun g : Away G s →+* Poly₂ K => Spec.map (CommRingCat.ofHom g) ≫ j) hRing
    _ = _ := by
      change Spec.map (CommRingCat.ofHom ((ρ₂).comp (originalCobleDVRPlaneDehom K))) ≫ j =
        Spec.map (CommRingCat.ofHom ρ₂) ≫
          Spec.map (CommRingCat.ofHom (originalCobleDVRPlaneDehom K)) ≫ j
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

theorem originalCobleDVRProjectiveMark_central_read [CharZero K] [IsAlgClosed K]
    (v : Fin 10 → K × K) (i : Fin 10) :
    Spec.map (CommRingCat.ofHom ρ) ≫ originalCobleDVRProjectiveMark K v i =
      (originalY0MarkedFieldPoint K (originalCobleFinTenOrder i) ≫
        literalSexticOriginalQuotientToPlane K) ≫ originalCobleDVRPlaneCut K := by
  rw [originalCobleDVRProjectiveMark, ← Category.assoc,
    originalCobleDVRMarkGraph_specialization_square K v i, Category.assoc,
    ← originalCobleDVRPlaneCut_native_X₀_arrow K, ← Category.assoc,
    originalCobleDVRMarkGraph_central_plane_read K i]

end EPIPaperISexticProj.E0AlgebraicSpecialization
