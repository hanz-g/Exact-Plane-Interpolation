import EPIPaperIActualOriginalUniformTailResiduals
import EPIPaperICommonLinkedConclusion
import EPI.ShiftStrip

/-! The actual terminal caller for the uniform tail of I §12:
the same original Prop. 3.2 Conclusion and the proved actual residual budgets
give the original generic plane exactness, without expected-dimension
assumptions on either residual. The physical two rank tests remain required
to obtain that very Conclusion. -/
namespace EPI.Incidence.Coble.ActualTail
noncomputable section
set_option autoImplicit false
open Finset Module EPI.Incidence.Marked
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.MarkedSlice
open EPIOneMarkedRees EPI.Incidence.Image EPIShared.ActualAtSitesMatrix

theorem actual_tail_residual_euler (d m a b : ℤ) :
    TwoWeights.euler (actualTailResidual d m a b) =
      EPI.Tail.χ d m + EPI.Tail.δ d m a b := by
  unfold TwoWeights.euler
  rw [← actual_tail_class_sq,← actual_tail_class_k,actual_tail_residual_class]
  exact EPI.Tail.Class.euler_term d m a b

theorem actual_tail_equal_euler (d m : ℤ) :
    TwoWeights.euler ((d,fun _ => m) : Div) = EPI.Tail.χ d m := by
  simpa [actualTailResidual,EPI.Tail.δ,EPI.Tail.fast,EPI.Tail.slow] using
    actual_tail_residual_euler d m 0 0

theorem actual_tail_residual_slow_pair (d m a b : ℤ) :
    pair (actualTailResidual d m a b) Cusp.slow = EPI.Tail.ts d m a b := by
  have hs : actualTailClass Cusp.slow = EPI.Tail.Class.slowCurve := by
    simp [actualTailClass,Cusp.slow,Cusp.systemClass,EPI.Tail.Class.slowCurve]
  rw [← actual_tail_class_inner,actual_tail_residual_class,hs]
  exact EPI.Tail.Class.slow_intersection d m a b

theorem actual_tail_residual_nat_remainder (d m a b : ℕ) :
    actualTailResidual d m a b = TwoWeights.remainder ((d,fun _ => m):Div) a b := by
  unfold actualTailResidual TwoWeights.remainder
  rw [natCast_zsmul,natCast_zsmul]
  abel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
  {f s : Bin (Geometric K)} {P : Fin 2 → Geometric K} {T : FastContacts.Family e v f}

theorem actual_original_uniform_exact_of_comparison (H : LocalModel e v f s P T)
    {D m : ℕ} {a b : ℤ} {n : ℕ} (p : EPI.Tail.Data D m a b)
    (h : TwoWeights.Disk.Conclusion v ((D,fun _ => m):Div)
      (actualTailResidual D m a b) n) :
    ∀ (L : Type*) [Field L] [CharZero L],
      BiranII.genericExact L (fun _ : Fin 10 => m) (D+1) := by
  intro L _ _
  have hb := actual_original_uniform_residuals H p
  have hcmp := h.1
  change (genericDim (ordersOf ((D,fun _ => m):Div))
      (((D,fun _ => m):Div).1.toNat+1):ℤ) ≤
    max (h0 v (actualTailResidual D m a b-Cusp.fast):ℤ)
      ((h0 v (actualTailResidual D m a b-Cusp.slow):ℤ) +
        pair (actualTailResidual D m a b) Cusp.slow -
          (TwoWeights.euler (actualTailResidual D m a b) -
            TwoWeights.euler ((D,fun _ => m):Div))) at hcmp
  simp only [Int.toNat_natCast] at hcmp
  rw [actual_tail_residual_slow_pair,actual_tail_residual_euler,actual_tail_equal_euler]
    at hcmp
  have hB : (genericDim (fun _ : Fin 10 => m) (D+1):ℤ) ≤ EPI.Tail.H D m := by
    exact hcmp.trans (max_le hb.1 (by have := hb.2; omega))
  have hN : genericDim (fun _ : Fin 10 => m) (D+1) ≤ (EPI.Tail.χ D m).toNat := by
    unfold EPI.Tail.H at hB
    omega
  exact EPI.Sextic.exact_of_bound L hN le_rfl

end
end EPI.Incidence.Coble.ActualTail
