import EPIPaperIActualOriginalTailRestriction
import EPI.CobleFamilyPencil

/-! The original zero-coordinate residual (I §12): peeling the actual adjacent
exceptional prime and using primitive multiples supplies the alternating cost
bound directly, without assuming a normal line comparison for an abstract curve. -/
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

theorem actual_original_tail_shifted_ray_hzero_le (H : LocalModel e v f s P T)
    (n c : ℕ) : h0 v (n • Cusp.ray + c • canonical) ≤ n/2+1 := by
  have i := H.rigid.1.marks.inj (sites_injective e)
  induction n generalizing c with
  | zero =>
    cases c with
    | zero => simp [h0_zero]
    | succ c =>
      have hd : ((0:ℕ) • Cusp.ray + (c+1) • canonical).1 < 0 := by
        rw [zero_smul,zero_add,Prod.smul_fst,nsmul_eq_mul]
        change ((c+1:ℕ):ℤ)*(-3) < 0
        omega
      rw [h0_negative hd]
      omega
  | succ n ih =>
    cases c with
    | zero =>
      rw [zero_smul,add_zero]
      exact (Cusp.primitive.multiples e H.rigid.1.marks.dim (n+1)).2
    | succ c =>
      rw [Cusp.primitive.peel H.rigid.1.strict_bound.toBound i n c]
      have h := ih c
      omega

theorem actual_original_tail_axis_class {Q : Div} {l k : ℤ}
    (g : (actualTailClass Q).Frame l 0 k) (hl : 0 ≤ l) (hk : k ≤ 0) :
    Q = (l/3).toNat • Cusp.ray + (-k).toNat • canonical := by
  let n := (l/3).toNat
  let c := (-k).toNat
  have hn : (n:ℤ) = l/3 := by
    exact Int.toNat_of_nonneg (by omega)
  have hc : (c:ℤ) = -k := Int.toNat_of_nonneg (by omega)
  obtain ⟨j,hj⟩ := g.axis
  have h3 : 3*(n:ℤ) = l := by omega
  change Q = n • Cusp.ray + c • canonical
  refine Prod.ext ?_ (funext fun j => ?_)
  · have hd : Q.1 = 5*l+0+3*k := g.degree
    simp [Cusp.ray,Cusp.systemClass,canonical,nsmul_eq_mul]
    omega
  · refine Fin.cases (motive:=fun i : Ten =>
      Q.2 i = (n • Cusp.ray + c • canonical).2 i) ?_ (fun i => ?_) j
    · have hm : Q.2 0 = 3*l+k := g.marked
      simp [Cusp.ray,Cusp.systemClass,canonical,nsmul_eq_mul]
      omega
    · have he : 3*Q.2 i.succ = 4*l+0+3*k := g.others i
      simp [Cusp.ray,Cusp.systemClass,canonical,nsmul_eq_mul]
      omega

theorem actual_original_tail_axis_hzero (H : LocalModel e v f s P T)
    {Q : Div} {l k : ℤ} (g : (actualTailClass Q).Frame l 0 k)
    (hl : 0 ≤ l) : (h0 v Q:ℤ) ≤ 1+l/6 := by
  by_cases hk : 0 < k
  · have hz := actual_original_tail_negative_hzero H (A:=Q) (Or.inr (Or.inr (by
      rw [g.coords.1,g.coords.2.1]
      exact ⟨by norm_num,hk⟩)))
    rw [hz]
    omega
  · have hk' : k ≤ 0 := le_of_not_gt hk
    let n := (l/3).toNat
    let c := (-k).toNat
    have he : Q = n • Cusp.ray + c • canonical :=
      actual_original_tail_axis_class g hl hk'
    have hn : (n:ℤ) = l/3 := Int.toNat_of_nonneg (by omega)
    have u := actual_original_tail_shifted_ray_hzero_le H n c
    rw [he]
    have ub : (h0 v (n • Cusp.ray + c • canonical):ℤ) ≤ ((n/2+1:ℕ):ℤ) := by
      exact_mod_cast u
    omega

end
end EPI.Incidence.Coble.ActualTail
