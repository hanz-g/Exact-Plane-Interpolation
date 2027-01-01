import EPIPaperIActualOriginalTailClassPrimeGeometry
import EPIMixedAdjointVanishing

/-! The residual dimension of I Lemma 11.1, on the actual original marked Coble model, not an abstract Surface hypothesis. -/
namespace EPI.Incidence.Coble.ActualTail
noncomputable section
set_option autoImplicit false
open Finset Module EPI.Incidence.Marked
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.MarkedSlice
open EPIOneMarkedRees EPI.Incidence.Image

theorem actual_original_tail_frame_nonnegative {Q : Div} {l S k : ℤ}
    (g : (actualTailClass Q).Frame l S k) (hl : 0 < l) (hS : 0 < S)
    (ha : EPI.Tail.Adjoint l S (k+1)) : Nonnegative Q := by
  have hk : -l ≤ 3 * (k+1) := by
    have e := ha.1
    have j : -(k+1) ≤ |k+1| := neg_le_abs _
    omega
  have hd : Q.1 = 5*l+S+3*k := g.degree
  have hm : Q.2 0 = 3*l+k := g.marked
  refine ⟨by omega,fun j => ?_⟩
  refine Fin.cases (motive:=fun i : Ten => 0 ≤ Q.2 i) ?_ (fun i => ?_) j
  · omega
  · have hn : 3*Q.2 i.succ = 4*l+S+3*k := g.others i
    omega

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
  {f s : Bin (Geometric K)} {P : Fin 2 → Geometric K} {T : FastContacts.Family e v f}

theorem actual_original_tail_adjoint_sections (H : LocalModel e v f s P T)
    {Q : Div} {l S k : ℤ} (g : (actualTailClass Q).Frame l S k)
    (hl : 0 < l) (hS : 0 < S) (ha : EPI.Tail.Adjoint l S (k+1)) :
    0 < norm (Q-canonical) ∧ EPI.Mixed.NonnegativeIntersections v (Q-canonical) ∧
      (finrank (Geometric K) (sections v Q):ℤ) = EPI.Tail.index l S k := by
  have hNB := g.nef_big hl hS ha
  have hBig : 0 < norm (Q-canonical) := by
    rw [← actual_tail_class_sq,actual_tail_class_minusK]
    exact hNB.1
  have hInter : EPI.Mixed.NonnegativeIntersections v (Q-canonical) := by
    intro R r
    exact r.induction (P:=fun A => 0 ≤ pair (Q-canonical) A)
      (by simp [pair]) (fun A c => by
        rw [← actual_tail_class_inner,actual_tail_class_minusK]
        exact hNB.2 _ (actual_original_tail_prime_geometry H c))
      (fun _ _ i j => by rw [add_pair]; exact add_nonneg i j)
  have hQ := actual_original_tail_frame_nonnegative g hl hS ha
  have hEuler : TwoWeights.euler Q = EPI.Tail.index l S k := by
    unfold TwoWeights.euler
    rw [← actual_tail_class_sq,← actual_tail_class_k]
    exact g.euler
  have hD := EPI.Mixed.adjoint_sections
    (H.rigid.1.marks.inj (sites_injective e)) hQ hBig hInter
  exact ⟨hBig,hInter,hD.trans hEuler⟩

theorem actual_original_tail_adjoint_hzero (H : LocalModel e v f s P T)
    {Q : Div} {l S k : ℤ} (g : (actualTailClass Q).Frame l S k)
    (hl : 0 < l) (hS : 0 < S) (ha : EPI.Tail.Adjoint l S (k+1)) :
    (h0 v Q:ℤ) = EPI.Tail.index l S k := by
  rw [h0_eq (actual_original_tail_frame_nonnegative g hl hS ha).1]
  exact (actual_original_tail_adjoint_sections H g hl hS ha).2.2

end
end EPI.Incidence.Coble.ActualTail
