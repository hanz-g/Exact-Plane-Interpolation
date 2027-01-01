import EPI.MarkedGermDisk

/-! Uniqueness over the entire one-variable power series ring by comparing the first possibly different coefficient. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]

open PowerSeries
variable {F : κ → Expression ι} {u : ι → K} {z z' : ι → PowerSeries K}

theorem advance_equal (d : Function.Injective (differential F u))
    (t : constantCoeff ∘ z = u) (h : run F X z' = run F X z) {n : ℕ} (l : 0 < n)
    (k : Van (X^n) (z'-z)) : Van (X^(n+1)) (z'-z) := by
  have p (i) : ∃ c, Change n (z i) (z' i) (jet (u i) c) := by
    obtain ⟨a,r⟩ := k i
    refine ⟨constantCoeff a,congrFun t i,a,?_,rfl⟩
    rw [← r,Pi.sub_apply]
    abel
  choose v w using p
  have r : differential F u v = 0 := by
    funext i
    have y := (change_eval (w:=vary u v) l w (F i)).coeff_eq
    change coeff n (run F X z' i) = coeff n (run F X z i) + differential F u v i at y
    rw [h] at y
    exact (add_left_cancel (y.symm.trans (add_zero _).symm))
  have e := d (r.trans (map_zero _).symm)
  intro i
  apply vanish_next (k i)
  have q := (w i).coeff_eq
  rw [e,Pi.zero_apply,jet_snd,add_zero] at q
  rw [Pi.sub_apply,map_sub,q,sub_self]

theorem series_unique (d : Function.Injective (differential F u))
    (t : constantCoeff ∘ z = u) (t' : constantCoeff ∘ z' = u)
    (h : run F X z' = run F X z) : z' = z := by
  have p (n : ℕ) : Van (X^(n+1)) (z'-z) := by
    induction n with
    | zero =>
      rw [pow_one]
      apply (residue K).zero
      funext i
      rw [Function.comp_apply,Pi.sub_apply,map_sub,Pi.zero_apply,sub_eq_zero]
      exact congrFun (t'.trans t.symm) i
    | succ n k => exact advance_equal d t h (Nat.succ_pos _) k
  apply sub_eq_zero.mp
  funext i
  apply (series_complete K).sep
  intro n
  exact (p n).weaken (pow_dvd_pow _ (Nat.le_succ n)) i

end
end EPI.Incidence.Implicit
