import EPIPaperIActualOriginalTailClassPrimeGeometry
import EPI.CobleFamilyPencil

/-! The actual residual restrictions to the prime F on the same original marked model.
The degree-plus-one cost suffices for the uniform fast residual without a smoothness assumption. -/
namespace EPI.Incidence.Coble.ActualTail
noncomputable section
set_option autoImplicit false
open Finset Module EPI.Incidence.Marked
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.MarkedSlice
open EPIOneMarkedRees EPI.Incidence.Image

theorem actual_tail_class_ray :
    actualTailClass Cusp.ray = EPI.Tail.Class.F := by
  simpa [EPI.Tail.Class.times] using actual_tail_class_ray_times 1

theorem actual_tail_class_ray_intersection (A : Div) :
    pair A Cusp.ray = (actualTailClass A).p := by
  rw [← EPI.Tail.Class.first,← actual_tail_class_ray,actual_tail_class_inner]
  exact commute _ _

theorem actual_tail_class_sub_ray (A : Div) :
    actualTailClass (A-Cusp.ray) = (actualTailClass A).subtractF 1 := by
  simp only [actualTailClass,EPI.Tail.Class.subtractF,EPI.Tail.Class.mk.injEq]
  refine ⟨?_,?_,funext fun i => ?_⟩
  · simp [Cusp.ray,Cusp.systemClass]
  · simp [Cusp.ray,Cusp.systemClass]
  · simp [Cusp.ray,Cusp.systemClass]

theorem actual_tail_class_p_add (A B : Div) :
    (actualTailClass (A+B)).p = (actualTailClass A).p + (actualTailClass B).p := by
  simp only [actualTailClass,EPI.Tail.Class.p,EPI.Tail.Class.total,Prod.fst_add,
    Prod.snd_add,Pi.add_apply,sum_add_distrib]
  ring

theorem actual_tail_class_q_add (A B : Div) :
    (actualTailClass (A+B)).q = (actualTailClass A).q + (actualTailClass B).q := by
  simp only [actualTailClass,EPI.Tail.Class.q,EPI.Tail.Class.total,Prod.fst_add,
    Prod.snd_add,Pi.add_apply,sum_add_distrib]
  ring

theorem actual_tail_class_k_add (A B : Div) :
    (actualTailClass (A+B)).k = (actualTailClass A).k + (actualTailClass B).k := by
  simp only [actual_tail_class_k,k_add]

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
  {f s : Bin (Geometric K)} {P : Fin 2 → Geometric K} {T : FastContacts.Family e v f}

theorem actual_original_tail_effective_coords (H : LocalModel e v f s P T)
    {A : Div} (h : Effective v A) :
    0 ≤ (actualTailClass A).p ∧ 0 ≤ (actualTailClass A).q ∧
      ((actualTailClass A).p = 0 → (actualTailClass A).k ≤ 0) := by
  refine h.induction (P:=fun A =>
    0 ≤ (actualTailClass A).p ∧ 0 ≤ (actualTailClass A).q ∧
      ((actualTailClass A).p = 0 → (actualTailClass A).k ≤ 0)) ?_ ?_ ?_
  · simp [actualTailClass,EPI.Tail.Class.p,EPI.Tail.Class.q,EPI.Tail.Class.k,
      EPI.Tail.Class.total]
  · intro B c
    have g := actual_original_tail_prime_geometry H c
    have x := g.toFuture.numbers
    refine ⟨x.1,x.2.1,fun h => ?_⟩
    obtain ⟨n,hn,_,he⟩ := g.toFuture.first_ray h
    exact g.cusp n hn he
  · intro B C b c
    rw [actual_tail_class_p_add,actual_tail_class_q_add,actual_tail_class_k_add]
    refine ⟨add_nonneg b.1 c.1,add_nonneg b.2.1 c.2.1,fun h => ?_⟩
    have hb : (actualTailClass B).p = 0 := by omega
    have hc : (actualTailClass C).p = 0 := by omega
    exact add_nonpos (b.2.2 hb) (c.2.2 hc)

theorem actual_original_tail_negative_hzero (H : LocalModel e v f s P T) {A : Div}
    (h : (actualTailClass A).p < 0 ∨ (actualTailClass A).q < 0 ∨
      ((actualTailClass A).p = 0 ∧ 0 < (actualTailClass A).k)) :
    h0 v A = 0 := by
  by_contra hn
  have g := actual_original_tail_effective_coords H
    (h0_positive.mp (Nat.pos_of_ne_zero hn))
  rcases h with h|h|⟨hp,hk⟩
  · exact (not_lt_of_ge g.1) h
  · exact (not_lt_of_ge g.2.1) h
  · exact (not_lt_of_ge (g.2.2 hp)) hk

omit [IsAlgClosed K] in
theorem actual_original_tail_restrict_ray (H : LocalModel e v f s P T) (A : Div) :
    h0 v A ≤ h0 v (A-Cusp.ray) + ((actualTailClass A).p+1).toNat := by
  have i := H.rigid.1.marks.inj (sites_injective e)
  obtain ⟨r,u,p⟩ := Cusp.primitive.equation H.rigid.1.strict_bound.toBound i
  rw [← actual_tail_class_ray_intersection]
  exact u.restrict_le i p A

theorem actual_original_tail_restrict_steps (H : LocalModel e v f s P T)
    {A : Div} {l S k : ℤ} (g : (actualTailClass A).Frame l S k)
    (hS : 0 ≤ S) (n : ℕ) (hn : l < 3*(n:ℤ)) :
    (h0 v A:ℤ) ≤ (3*S+1)*(n:ℤ) := by
  induction n generalizing A l with
  | zero =>
    have hq := g.coords.2.2
    have hz := actual_original_tail_negative_hzero H
      (A:=A) (Or.inr (Or.inl (by omega)))
    simp [hz]
  | succ n ih =>
    have g' : (actualTailClass (A-Cusp.ray)).Frame (l-3) S k := by
      rw [actual_tail_class_sub_ray]
      simpa only [mul_one] using g.subtract 1
    have hi := ih g' (by omega)
    have hR := actual_original_tail_restrict_ray H A
    rw [g.coords.2.1] at hR
    have hR' : (h0 v A:ℤ) ≤ (h0 v (A-Cusp.ray):ℤ) + ((3*S+1).toNat:ℤ) := by
      exact_mod_cast hR
    rw [Int.toNat_of_nonneg (show 0 ≤ 3*S+1 by omega)] at hR'
    simp only [Nat.cast_succ,mul_add,mul_one]
    omega

theorem actual_original_tail_restrict_bound (H : LocalModel e v f s P T)
    {A : Div} {l S k : ℤ} (g : (actualTailClass A).Frame l S k)
    (hl : 0 ≤ l) (hS : 0 ≤ S) :
    (h0 v A:ℤ) ≤ (3*S+1)*(1+l/3) := by
  have he : (((1+l/3).toNat:ℕ):ℤ) = 1+l/3 := by omega
  rw [← he]
  exact actual_original_tail_restrict_steps H g hS _ (by omega)

end
end EPI.Incidence.Coble.ActualTail
