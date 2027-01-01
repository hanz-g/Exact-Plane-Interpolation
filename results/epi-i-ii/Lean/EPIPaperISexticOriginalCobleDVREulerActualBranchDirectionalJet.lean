import EPIPaperISexticOriginalCobleDVRActualEulerPrescribedArc

/-! Actual directional derivative in the moving-centre residual: its
first coefficient at each true normalized branch is literally the
prescribed Hessian value after the known A(a)^6/P'(a)^2 scaling. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open EPIPaperI.ActualPlaneChartZero (Poly₂)
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev M (i : Fin 10) := originalCobleFinTenOrder i
private abbrev C (i : Fin 10) := originalY0MarkedAffineRead K (M i)
private abbrev p (i : Fin 10) (j : Fin 2) := C K i (actualAffineImageJetCoord K j)
private abbrev branchParam (i : Fin 10) (b : Bool) :=
  originalCobleEulerAllBranchParameter K (b,M i)
private theorem actualBranchParam_unit (i : Fin 10) (b : Bool) : IsUnit (branchParam K i b) :=
  isUnit_iff_ne_zero.mpr
    (EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) (b,M i))
private abbrev tangent (i : Fin 10) (b : Bool) : Fin 2 → K :=
  if b then originalCobleMarkedRightTangent K i else originalCobleMarkedLeftTangent K i

/-- This is the exact polynomial multiplying τ in the strict moving
residual after evaluating old coefficients. -/
def originalCobleEulerDVRDirectionalPolynomial (v : Fin 10 → K × K) (i : Fin 10) : Poly₂ K :=
  MvPolynomial.pderiv 0 (literalOriginalY0Equation K) * MvPolynomial.C (v i).1 +
    MvPolynomial.pderiv 1 (literalOriginalY0Equation K) * MvPolynomial.C (v i).2

private theorem actualBranchCenter_read (i : Fin 10) (b : Bool) :
    actualAffineImageParamRead K (branchParam K i b) (actualBranchParam_unit K i b) = C K i := by
  cases b
  · rfl
  · exact (EPI.Roster.model.pair_affineImageRead_eq
      (EPI.Roster.embed K) (EPI.Roster.embed_injective K) (M i)).symm

private theorem actualBranchTangent_read (i : Fin 10) (b : Bool) (j : Fin 2) :
    actualAffineImageJetCoefficient K (branchParam K i b) (actualBranchParam_unit K i b) j =
      tangent K i b j := by cases b <;> rfl

abbrev originalCobleEulerDVRPlaneBranchDual (i : Fin 10) (b : Bool) :
    Poly₂ K →+* TrivSqZeroExt K K :=
  literalPlaneDualEval K (p K i 0) (p K i 1) (tangent K i b 0) (tangent K i b 1)

theorem originalCobleEulerDVRPlaneBranchDual_is_actual_jet (i : Fin 10) (b : Bool) :
    originalCobleEulerDVRPlaneBranchDual K i b =
      (actualAffineImageParamJet K (branchParam K i b) (actualBranchParam_unit K i b)).comp
        (Ideal.Quotient.mk (affineImageIdeal K)) := by
  let E := originalCobleEulerDVRPlaneBranchDual K i b
  let J := actualAffineImageParamJet K (branchParam K i b) (actualBranchParam_unit K i b)
  have hcoord (j : Fin 2) : J (actualAffineImageJetCoord K j) =
      (p K i j,tangent K i b j) := by
    apply TrivSqZeroExt.ext
    · exact (RingHom.congr_fun
        (actualAffineImageParamJet_reduce K (branchParam K i b) (actualBranchParam_unit K i b))
        (actualAffineImageJetCoord K j)).trans
          (RingHom.congr_fun (actualBranchCenter_read K i b) (actualAffineImageJetCoord K j))
    · exact actualBranchTangent_read K i b j
  change E = J.comp (Ideal.Quotient.mk (affineImageIdeal K))
  apply MvPolynomial.ringHom_ext
  · intro c
    change E (MvPolynomial.C c) = J (algebraMap K (AffineImageRing K) c)
    rw [actualAffineImageParamJet_scalar K (branchParam K i b) (actualBranchParam_unit K i b) c]
    exact MvPolynomial.eval₂Hom_C _ _ _
  · intro j
    change E (MvPolynomial.X j) = J (actualAffineImageJetCoord K j)
    rcases ((show ∀ j : Fin 2, j=0 ∨ j=1 by decide) j) with rfl | rfl
    · exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (hcoord 0).symm
    · exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (hcoord 1).symm

omit [CharZero K] [IsAlgClosed K] in
private theorem oldEulerDualFst_eval (u v du dv : K) (F : Poly₂ K) :
    (literalPlaneDualEval K u v du dv F).fst = literalPlanePointEval K u v F := by
  let E := literalPlaneDualEval K u v du dv
  let φ := literalPlanePointEval K u v
  let fst := (TrivSqZeroExt.fstHom K K K).toRingHom
  have hEC (c : K) : E (MvPolynomial.C c) = (c,0) := MvPolynomial.eval₂Hom_C _ _ _
  have hSC (c : K) : φ (MvPolynomial.C c) = c := MvPolynomial.eval₂Hom_C _ _ _
  have hE0 : E (MvPolynomial.X 0) = (u,du) := MvPolynomial.eval₂Hom_X' _ _ _
  have hE1 : E (MvPolynomial.X 1) = (v,dv) := MvPolynomial.eval₂Hom_X' _ _ _
  have hS0 : φ (MvPolynomial.X 0) = u := MvPolynomial.eval₂Hom_X' _ _ _
  have hS1 : φ (MvPolynomial.X 1) = v := MvPolynomial.eval₂Hom_X' _ _ _
  have h : fst.comp E = φ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change (E (MvPolynomial.C c)).fst = φ (MvPolynomial.C c)
      exact (congrArg (fun z : TrivSqZeroExt K K => z.fst) (hEC c)).trans (hSC c).symm
    · intro j
      change (E (MvPolynomial.X j)).fst = φ (MvPolynomial.X j)
      rcases ((show ∀ j : Fin 2, j=0 ∨ j=1 by decide) j) with rfl | rfl
      · exact (congrArg (fun z : TrivSqZeroExt K K => z.fst) hE0).trans hS0.symm
      · exact (congrArg (fun z : TrivSqZeroExt K K => z.fst) hE1).trans hS1.symm
  exact RingHom.congr_fun h F

theorem originalCobleEulerDVRDirectionalJet_const_zero (v : Fin 10 → K × K) (i : Fin 10) (b : Bool) :
    (originalCobleEulerDVRPlaneBranchDual K i b (originalCobleEulerDVRDirectionalPolynomial K v i)).fst = 0 := by
  let F := originalCobleEulerDVRDirectionalPolynomial K v i
  let e := literalPlanePointEval K (p K i 0) (p K i 1)
  change (literalPlaneDualEval K (p K i 0) (p K i 1) (tangent K i b 0) (tangent K i b 1) F).fst = 0
  rw [oldEulerDualFst_eval]
  obtain ⟨h₀,h₁⟩ := literalOriginalY0Gradient_zero_atRoster K EPI.Roster.model
    (EPI.Roster.embed K) (EPI.Roster.embed_injective K) (M i)
  have h0 : e (MvPolynomial.pderiv 0 (literalOriginalY0Equation K)) = 0 := h₀
  have h1 : e (MvPolynomial.pderiv 1 (literalOriginalY0Equation K)) = 0 := h₁
  change e F = 0
  simp only [F,originalCobleEulerDVRDirectionalPolynomial,map_add,map_mul,h0,h1,zero_mul,add_zero]

omit [CharZero K] [IsAlgClosed K] in
private theorem oldEulerDual_snd_mul_scalar (x : TrivSqZeroExt K K) (w : K) :
    (x * (algebraMap K (TrivSqZeroExt K K) w)).snd = x.snd*w := by
  change x.fst * 0 + x.snd * w = x.snd * w
  rw [mul_zero,zero_add]

theorem originalCobleEulerDVRDirectionalJet_Hessian (v : Fin 10 → K × K) (i : Fin 10) (b : Bool) :
    (originalCobleEulerDVRPlaneBranchDual K i b (originalCobleEulerDVRDirectionalPolynomial K v i)).snd =
      originalCobleTangentHessianRowValue K (tangent K i b) (originalCobleDVRActualMarkedHessian K i) (v i) := by
  let E := originalCobleEulerDVRPlaneBranchDual K i b
  let F := literalOriginalY0Equation K
  let w := v i
  have hC (x : K) : E (MvPolynomial.C x) = algebraMap K (TrivSqZeroExt K K) x :=
    MvPolynomial.eval₂Hom_C _ _ _
  have hd (j : Fin 2) : (E (MvPolynomial.pderiv j F)).snd =
      originalCobleDVRActualMarkedHessian K i 0 j * tangent K i b 0 +
        originalCobleDVRActualMarkedHessian K i 1 j * tangent K i b 1 :=
    literalPlaneDualEval_snd K (MvPolynomial.pderiv j F) (p K i 0) (p K i 1)
      (tangent K i b 0) (tangent K i b 1)
  change (E (MvPolynomial.pderiv 0 F * MvPolynomial.C w.1 +
    MvPolynomial.pderiv 1 F * MvPolynomial.C w.2)).snd = _
  have hmul (j : Fin 2) (x : K) :
      (E (MvPolynomial.pderiv j F) * E (MvPolynomial.C x)).snd =
        (E (MvPolynomial.pderiv j F)).snd * x :=
    (congrArg (fun z : TrivSqZeroExt K K => (E (MvPolynomial.pderiv j F)*z).snd) (hC x)).trans
      (oldEulerDual_snd_mul_scalar K _ x)
  rw [map_add,TrivSqZeroExt.snd_add,map_mul,map_mul]
  refine (congrArg₂ (· + ·) (hmul 0 w.1) (hmul 1 w.2)).trans ?_
  rw [hd,hd]
  dsimp only [originalCobleTangentHessianRowValue]
  ring

theorem originalCobleEulerDVRDirectionalJet_scaled (v : Fin 10 → K × K) (i : Fin 10) (b : Bool) :
    originalCobleEulerCoframeFieldScale K (b,M i) *
      (originalCobleEulerDVRPlaneBranchDual K i b (originalCobleEulerDVRDirectionalPolynomial K v i)).snd =
        originalCobleDVRActualEulerBranchValue K v (b,M i) := by
  rw [originalCobleEulerDVRDirectionalJet_Hessian]
  unfold originalCobleDVRActualEulerBranchValue
  simp only [Equiv.symm_apply_apply]
  rw [originalCobleDVRMarkedArc_velocity]
  cases b <;> rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
