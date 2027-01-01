import EPIPaperIActualOriginalTailAdjointSections
import EPIPaperIActualOriginalTailAxis
import EPI.TailResidual

/-! The two true residual systems of I §12 on the original marked model.
The numerical allowance is reused, with the actual F-restriction bound and
the actual primitive-adjacent peeling at S=0. No abstract Surface/Limit. -/
namespace EPI.Incidence.Coble.ActualTail
noncomputable section
set_option autoImplicit false
open Finset Module EPI.Incidence.Marked
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.MarkedSlice
open EPIOneMarkedRees EPI.Incidence.Image

def actualTailResidual (d m a b : ℤ) : Div :=
  ((d,fun _ => m) : Div) - a • Cusp.fast - b • Cusp.slow

theorem actual_tail_residual_class (d m a b : ℤ) :
    actualTailClass (actualTailResidual d m a b) = EPI.Tail.Class.term d m a b := by
  simp only [actualTailResidual,actualTailClass,EPI.Tail.Class.term,EPI.Tail.Class.mk.injEq]
  refine ⟨?_,?_,funext fun i => ?_⟩
  · simp [Cusp.fast,Cusp.slow,Cusp.systemClass,mul_comm]
  · simp [Cusp.fast,Cusp.slow,Cusp.systemClass,mul_comm]
  · simp [Cusp.fast,Cusp.slow,Cusp.systemClass,mul_comm]

theorem actual_tail_residual_sub_fast (d m a b : ℤ) :
    actualTailResidual d m a b - Cusp.fast = actualTailResidual d m (a+1) b := by
  unfold actualTailResidual
  rw [add_smul,one_smul]
  abel

theorem actual_tail_residual_sub_slow (d m a b : ℤ) :
    actualTailResidual d m a b - Cusp.slow = actualTailResidual d m a (b+1) := by
  unfold actualTailResidual
  rw [add_smul,one_smul]
  abel

theorem actual_tail_fast_frame (d m a b : ℤ) :
    (actualTailClass (actualTailResidual d m a b-Cusp.fast)).Frame
      (EPI.Tail.ell d m a-4) (EPI.Tail.s d m a b-14) (EPI.Tail.κ d m a b-11) := by
  rw [actual_tail_residual_sub_fast,actual_tail_residual_class]
  exact EPI.Tail.Class.fast_frame d m a b

theorem actual_tail_slow_frame (d m a b : ℤ) :
    (actualTailClass (actualTailResidual d m a b-Cusp.slow)).Frame
      (EPI.Tail.ell d m a) (EPI.Tail.s d m a b-3) (EPI.Tail.κ d m a b-1) := by
  rw [actual_tail_residual_sub_slow,actual_tail_residual_class]
  exact EPI.Tail.Class.slow_frame d m a b

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
  {f s : Bin (Geometric K)} {P : Fin 2 → Geometric K} {T : FastContacts.Family e v f}

theorem actual_original_uniform_fast_residual (H : LocalModel e v f s P T)
    {d m a b : ℤ} (p : EPI.Tail.Data d m a b) :
    (h0 v (actualTailResidual d m a b-Cusp.fast):ℤ) ≤ EPI.Tail.H d m := by
  let A := actualTailResidual d m a b-Cusp.fast
  let l := EPI.Tail.ell d m a-4
  let S := EPI.Tail.s d m a b-14
  have g : (actualTailClass A).Frame l S (EPI.Tail.κ d m a b-11) :=
    actual_tail_fast_frame d m a b
  change (h0 v A:ℤ) ≤ EPI.Tail.H d m
  by_cases hs : EPI.Tail.s d m a b < 14
  · have hS : S < 0 := by change EPI.Tail.s d m a b-14 < 0; omega
    have hz := actual_original_tail_negative_hzero H (A:=A) (Or.inl (by
      rw [g.coords.2.1]
      omega))
    rw [hz,Int.natCast_zero]
    exact EPI.Tail.H_nonneg d m
  · have hS : 0 ≤ S := by change 0 ≤ EPI.Tail.s d m a b-14; omega
    have hl : 0 ≤ l := by
      change 0 ≤ EPI.Tail.ell d m a-4
      have := p.ell_bounds.1
      omega
    have hB := actual_original_tail_restrict_bound H g hl hS
    have hcount : 3*(1+l/3) ≤ EPI.Tail.ell d m a-1 := by
      change 3*(1+(EPI.Tail.ell d m a-4)/3) ≤ EPI.Tail.ell d m a-1
      omega
    have hI : (3*S+1)*(1+l/3) ≤ (S+1)*(EPI.Tail.ell d m a-1) := by
      calc
        _ ≤ (3*(S+1))*(1+l/3) := mul_le_mul_of_nonneg_right (by omega) (by omega)
        _ = (S+1)*(3*(1+l/3)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcount (by omega)
    have hA : (S+1)*(EPI.Tail.ell d m a-1) < EPI.Tail.χ d m :=
      p.fast_allowance (le_of_not_gt hs)
    exact hB.trans (hI.trans (hA.le.trans (EPI.Tail.chi_le d m)))

theorem actual_original_uniform_slow_residual (H : LocalModel e v f s P T)
    {d m a b : ℤ} (p : EPI.Tail.Data d m a b) :
    (h0 v (actualTailResidual d m a b-Cusp.slow):ℤ) ≤
      EPI.Tail.H d m + EPI.Tail.δ d m a b - EPI.Tail.ts d m a b := by
  let A := actualTailResidual d m a b-Cusp.slow
  let l := EPI.Tail.ell d m a
  let S := EPI.Tail.s d m a b-3
  let k := EPI.Tail.κ d m a b-1
  have g : (actualTailClass A).Frame l S k := actual_tail_slow_frame d m a b
  have hl : 0 < l := by
    change 0 < EPI.Tail.ell d m a
    have := p.ell_bounds.1
    omega
  have y : (EPI.Tail.ts d m a b:ℝ) < EPI.Tail.δ d m a b := by
    linarith only [p.size.total.1,p.size.slowDegree.2,p.scale_pos]
  have w : EPI.Tail.ts d m a b < EPI.Tail.δ d m a b := by exact_mod_cast y
  have j := EPI.Tail.H_nonneg d m
  change (h0 v A:ℤ) ≤ EPI.Tail.H d m+EPI.Tail.δ d m a b-EPI.Tail.ts d m a b
  rcases lt_trichotomy (EPI.Tail.s d m a b) 3 with t|t|t
  · have hS : S < 0 := by change EPI.Tail.s d m a b-3 < 0; omega
    have hz := actual_original_tail_negative_hzero H (A:=A) (Or.inl (by
      rw [g.coords.2.1]
      omega))
    rw [hz,Int.natCast_zero]
    omega
  · have hS : S = 0 := by change EPI.Tail.s d m a b-3 = 0; omega
    have g' : (actualTailClass A).Frame l 0 k := hS ▸ g
    have hA := actual_original_tail_axis_hzero H g' hl.le
    have hB := p.zero_allowance t
    change (h0 v A:ℤ) ≤ 1+EPI.Tail.ell d m a/6 at hA
    omega
  · have hS : 0 < S := by change 0 < EPI.Tail.s d m a b-3; omega
    have ha : EPI.Tail.Adjoint l S (k+1) := by
      change EPI.Tail.Adjoint (EPI.Tail.ell d m a)
        (EPI.Tail.s d m a b-3) (EPI.Tail.κ d m a b-1+1)
      rw [sub_add_cancel]
      exact p.adjoint t
    have hD := actual_original_tail_adjoint_hzero H g hl hS ha
    change (h0 v A:ℤ) = EPI.Tail.index (EPI.Tail.ell d m a)
      (EPI.Tail.s d m a b-3) (EPI.Tail.κ d m a b-1) at hD
    rw [hD,EPI.Tail.slow_target]
    have i := EPI.Tail.chi_le d m
    omega

theorem actual_original_uniform_residuals (H : LocalModel e v f s P T)
    {d m a b : ℤ} (p : EPI.Tail.Data d m a b) :
    (h0 v (actualTailResidual d m a b-Cusp.fast):ℤ) ≤ EPI.Tail.H d m ∧
    (h0 v (actualTailResidual d m a b-Cusp.slow):ℤ) ≤
      EPI.Tail.H d m + EPI.Tail.δ d m a b - EPI.Tail.ts d m a b :=
  ⟨actual_original_uniform_fast_residual H p,actual_original_uniform_slow_residual H p⟩

end
end EPI.Incidence.Coble.ActualTail
