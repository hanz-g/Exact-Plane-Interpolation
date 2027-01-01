import EPIPaperIActualOriginalUniformTailResiduals
import EPI.MiddleTests

/-! The middle finite residual tests use Elementary, not the stronger
uniform allowance. Their literal same marked Coble surface bounds follow
from actual negative-prime geometry, the actual zero-axis lemma, and
actual adjoint sections. The finite certificate is not recomputed. -/
namespace EPI.Incidence.Coble.ActualTail
noncomputable section
set_option autoImplicit false
open Finset Module EPI.Incidence.Marked
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.MarkedSlice
open EPIOneMarkedRees EPI.Incidence.Image
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
  {f s : Bin (Geometric K)} {P : Fin 2 → Geometric K} {T : FastContacts.Family e v f}

theorem actual_original_elementary_hzero (H : LocalModel e v f s P T)
    {A : Div} {l S k h : ℤ} (g : (actualTailClass A).Frame l S k)
    (r : EPI.Tail.Elementary l S k h) : (h0 v A:ℤ) ≤ h := by
  obtain ⟨hn,hCase⟩ := r
  rcases hCase with hneg|hleft|⟨hz,hk|hallow⟩|⟨hS,hl,ha,hi⟩
  · rw [actual_original_tail_negative_hzero H (A:=A) (Or.inl (by rw [g.coords.2.1]; omega))]
    exact hn
  · rw [actual_original_tail_negative_hzero H (A:=A) (Or.inr (Or.inl (by rw [g.coords.2.2]; omega)))]
    exact hn
  · rw [actual_original_tail_negative_hzero H (A:=A) (Or.inr (Or.inr (by
      rw [g.coords.1,g.coords.2.1,hz]
      exact ⟨by norm_num,hk⟩)))]
    exact hn
  · by_cases hl : l < 0
    · rw [actual_original_tail_negative_hzero H (A:=A) (Or.inr (Or.inl (by rw [g.coords.2.2]; omega)))]
      exact hn
    have b := actual_original_tail_axis_hzero H (hz ▸ g) (le_of_not_gt hl)
    omega
  · rw [actual_original_tail_adjoint_hzero H g hl hS ha]
    exact hi

theorem actual_original_middle_residuals (H : LocalModel e v f s P T)
    {d m a b : ℤ} (p : EPI.Tail.Middle.residualTests d m a b) :
    (h0 v (actualTailResidual d m a b-Cusp.fast):ℤ) ≤ EPI.Tail.H d m ∧
    (h0 v (actualTailResidual d m a b-Cusp.slow):ℤ) ≤
      EPI.Tail.H d m + EPI.Tail.δ d m a b - EPI.Tail.ts d m a b :=
  ⟨actual_original_elementary_hzero H (actual_tail_fast_frame d m a b) p.1,
    actual_original_elementary_hzero H (actual_tail_slow_frame d m a b) p.2⟩

end
end EPI.Incidence.Coble.ActualTail
