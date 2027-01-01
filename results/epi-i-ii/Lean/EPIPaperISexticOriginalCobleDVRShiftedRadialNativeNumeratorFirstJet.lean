import EPIPaperISexticOriginalCobleDVRShiftedRadialCoordinates
import EPIPaperISexticOriginalCobleDVRShiftedRadialBranchFirstJet

/-! The actual shifted chart uses the degree-one index sep² times the
literal shifted radius. We compute its first jet on the same original
branches, keeping the nonzero true separator residue. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIOneMarkedRees
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev p := originalCobleDVRMarkedArc K v
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev Z := originalCobleEulerDVRPlaneBranchDual K

private theorem shiftedCentralCoordinate_zero (i : Fin 10) :
    PowerSeries.constantCoeff (markCoordinate (p K v i) 0) = originalCobleOldRosterA K i := by
  change PowerSeries.constantCoeff (PowerSeries.C (originalCobleOldRosterA K i) +
    PowerSeries.C (v i).1 * PowerSeries.X) = _
  simp only [map_add,map_mul,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,mul_zero,add_zero]

private theorem shiftedCentralCoordinate_one (i : Fin 10) :
    PowerSeries.constantCoeff (markCoordinate (p K v i) 1) = originalCobleOldRosterB K i := by
  change PowerSeries.constantCoeff (PowerSeries.C (originalCobleOldRosterB K i) +
    PowerSeries.C (v i).2 * PowerSeries.X) = _
  simp only [map_add,map_mul,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,mul_zero,add_zero]

private theorem oldBranchZeroRead_comp_actual_cut (i : Fin 10) (b : Bool) :
    (((TrivSqZeroExt.fstHom K K K).toRingHom).comp (Z K i b)).comp (ρ K) =
      (PowerSeries.constantCoeff : PowerSeries K →+* K).comp
        (MvPolynomial.eval (markCoordinate (p K v i))) := by
  let P := p K v i
  let e := Z K i b
  let A : K := originalCobleOldRosterA K i
  let B : K := originalCobleOldRosterB K i
  let d : Fin 2 → K := if b then originalCobleMarkedRightTangent K i else originalCobleMarkedLeftTangent K i
  let u := d 0
  let w := d 1
  have hb (x : K) : e (MvPolynomial.C x) = (x,0) := MvPolynomial.eval₂Hom_C _ _ _
  have h₀ : e (MvPolynomial.X (0 : Fin 2)) = (A,u) := by
    change literalPlaneDualEval K A B u w (MvPolynomial.X (0 : Fin 2)) = (A,u)
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have h₁ : e (MvPolynomial.X (1 : Fin 2)) = (B,w) := by
    change literalPlaneDualEval K A B u w (MvPolynomial.X (1 : Fin 2)) = (B,w)
    exact MvPolynomial.eval₂Hom_X' _ _ _
  apply MvPolynomial.ringHom_ext
  · intro s
    change (e (ρ K (MvPolynomial.C s))).fst =
      PowerSeries.constantCoeff (MvPolynomial.eval (markCoordinate P) (MvPolynomial.C s))
    rw [MvPolynomial.map_C,MvPolynomial.eval_C]
    exact congrArg (fun r : TrivSqZeroExt K K => r.fst) (hb (PowerSeries.constantCoeff s))
  · intro j
    change (e (ρ K (MvPolynomial.X j))).fst =
      PowerSeries.constantCoeff (MvPolynomial.eval (markCoordinate P) (MvPolynomial.X j))
    rw [MvPolynomial.map_X,MvPolynomial.eval_X]
    rcases ((show ∀ a : Fin 2, a=0 ∨ a=1 by decide) j) with rfl | rfl
    · exact (congrArg (fun r : TrivSqZeroExt K K => r.fst) h₀).trans
        (shiftedCentralCoordinate_zero K v i).symm
    · exact (congrArg (fun r : TrivSqZeroExt K K => r.fst) h₁).trans
        (shiftedCentralCoordinate_one K v i).symm

theorem originalCobleDVR_shifted_branch_separator_nonzero (i : Fin 10) (b : Bool) :
    (Z K i b (ρ K (separator (p K v) i))).fst ≠ 0 := by
  have e := RingHom.congr_fun (oldBranchZeroRead_comp_actual_cut K v i b) (separator (p K v) i)
  exact fun hz => separator_residue_at_mark_ne (p K v) (originalCobleDVRMarkedArc_central_injective K v) i
    (e.symm.trans hz)

omit [CharZero K] [IsAlgClosed K] in
private theorem shiftedDualSnd_mul (a b : TrivSqZeroExt K K) :
    (a*b).snd=a.fst*b.snd+a.snd*b.fst := rfl

theorem originalCobleDVR_shifted_native_chart_index_has_branch_firstJet
    (i : Fin 10) (b : Bool) :
    ∃ c : K, (c=0 ∨ c=1) ∧
      (Z K i b (ρ K (originalCobleDVRShiftedRadialChartIndex K v i c).val)).snd ≠ 0 := by
  obtain ⟨c,hc,hwJet⟩ := originalCobleDVR_shifted_radius_some_actual_firstJet K v i b
  let e := Z K i b
  let s := separator (p K v) i
  let w := originalCobleDVRShiftedRadialPolynomial K v i c
  let Q := originalCobleDVRShiftedRadialChartIndex K v i c
  let F := e.comp (ρ K)
  have hQ : Q.val = s*(s*w) := rfl
  have hMult : e (ρ K Q.val) = (F s)^2 * F w := by
    change F Q.val = _
    rw [hQ,map_mul F,map_mul F,pow_two,mul_assoc]
  have hw₀ : (F w).fst=0 := congrArg (fun r : TrivSqZeroExt K K => r.fst)
    (originalCobleDVR_shifted_radius_branch_dual_read K v i b c)
  let fst := (TrivSqZeroExt.fstHom K K K).toRingHom
  have hPow : ((F s)^2).fst = ((F s).fst)^2 := map_pow fst _ _
  have hS : (F s).fst ≠ 0 := originalCobleDVR_shifted_branch_separator_nonzero K v i b
  have hRead : (e (ρ K Q.val)).snd = ((F s).fst)^2 * (F w).snd :=
    (congrArg (fun r : TrivSqZeroExt K K => r.snd) hMult).trans
     ((shiftedDualSnd_mul K _ _).trans (by rw [hPow,hw₀,mul_zero,add_zero]))
  exact ⟨c,hc,fun hz => (mul_ne_zero (pow_ne_zero 2 hS) hwJet) (hRead.symm.trans hz)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
