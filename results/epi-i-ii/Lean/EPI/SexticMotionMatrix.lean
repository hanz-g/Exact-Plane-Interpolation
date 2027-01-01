import EPI.ParameterJets

/-! The deformation matrix is indexed by a branch, a scalar test and
a Taylor coefficient. Its special kernel passes all the contact tests. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
open LinearMap
variable {d m : ℕ}
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

def pathForm (c l : K) (e : Contact) (a : BasisIndex d) :=
  mono a (C (sw c)) (alongX c l e) (alongY c l e) * (alongF c l e)^power a

theorem path_eval (c l r : K) (e : Contact) (a : BasisIndex d) :
    (pathForm c l e a).eval (C r) =
      mono a (sw c) ((alongX c l e).eval (C r)) ((alongY c l e).eval (C r)) *
        ((alongF c l e).eval (C r))^power a := by
  simp only [pathForm,mono,eval_mul,eval_pow,eval_C]

theorem path_zero (c l : K) (e : Contact) (a : BasisIndex d) :
    (pathForm c l e a).eval (C 0) = scaleR (T c)^d * traceAt c l a := by
  rw [path_eval,map_zero,alongX,alongY,eval_line_zero,eval_line_zero,along_zero,
    sw,sx,sy,mono_scale,traceAt,tr,mul_pow,← pow_mul]
  have h : iw a + ix a + iy a + 6*power a = d := by have := weight a;omega
  conv_rhs => lhs; rw [← h,pow_add]
  ring

theorem section_zero (c l : K) (e : Contact) (v : BasisIndex d → K) :
    sectionAt (pathForm c l e) 0 v = scaleR (T c)^d * traceSum c l v := by
  rw [sectionAt,traceSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [path_zero,mul_left_comm]

abbrev TestIndex (d : ℕ) := Contact × Fin (d/6+1)

def motion (c : K) (d m : ℕ) : Matrix (TestIndex d × Fin m) (BasisIndex d) K[X] :=
  testMatrix m (fun i => param c i.1) (fun i => pathForm c (sample K i.2) i.1)

theorem motion_iff (c r : K) (v : BasisIndex d → K) :
    (atParam (motion c d m) r).mulVecLin v = 0 ↔
    ∀ e (i : Fin (d/6+1)), (X - C (param c e))^m ∣ sectionAt (pathForm c (sample K i) e) r v := by
  rw [motion,test_iff]
  exact Prod.forall

theorem motion_special (c : K) (v : BasisIndex d → K) :
    v ∈ ker (atParam (motion c d m) 0).mulVecLin ↔ Good c m v := by
  rw [mem_ker,motion_iff,Good]
  refine forall_congr' fun e => forall_congr' fun i => ?_
  rw [section_zero]
  have hn : ¬ X - C (param c e) ∣ scaleR (T c) := fun h =>
    scaleR_at c e (dvd_iff_isRoot.mp h)
  have n := prime_X_sub_C (param c e)
  exact ⟨fun h => n.pow_dvd_of_dvd_mul_left _ (fun g => hn (n.dvd_of_dvd_pow g)) h,
    fun h => dvd_mul_of_dvd_right h _⟩

end
end EPI.Roster.Direct
