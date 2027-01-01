import EPI.GrowthApplications

/-! Iterated ten-point replacement with a finite outer range. Transport
the original length as an integer at every stage, avoiding accumulated
rounding of intermediate critical orders. -/
namespace EPI.Blocks
open BiranII EPIShared.ActualAtSitesMatrix Module
noncomputable section
set_option autoImplicit false

variable {α β : Type*} [Fintype α] [Fintype β] {n : α → ℕ} {a b m N : ℕ}

theorem ExactAll.rename (v : ExactAll n) (e : β ≃ α) : ExactAll (n ∘ e) := by
  intro d
  rw [← genericExact_iff_primeTest (K:=ℚ)]
  exact rename_exact e n ((genericExact_iff_primeTest _ _).mpr (v d))

def copies (a : ℕ) (n : α → ℕ) : Fin a × α → ℕ := fun i => n i.2

theorem length_copies (a : ℕ) (n : α → ℕ) :
    jetLength (copies a n) = a * jetLength n := by
  simp [jetLength,copies,Fintype.sum_prod_type]

theorem single_copy (v : ExactAll n) : ExactAll (copies 1 n) := by
  let e : Fin 1 × α ≃ α :=
    ⟨Prod.snd,fun i => (0,i),fun i => Prod.ext (Subsingleton.elim _ _) rfl,fun _ => rfl⟩
  exact v.rename e

theorem combine_copies
    (v : ExactAll (allOrders (J:=fun _ : Fin a => Fin b × α) (fun _ => copies b n))) :
    ExactAll (copies (a*b) n) := by
  let f : Fin (a*b) ≃ Fin a × Fin b := Fintype.equivOfCardEq (by simp)
  let e : Fin (a*b) × α ≃ (Σ _ : Fin a, Fin b × α) :=
    { toFun := fun i => ⟨(f i.1).1,(f i.1).2,i.2⟩
      invFun := fun i => (f.symm (i.1,i.2.1),i.2.2)
      left_inv := by rintro ⟨i,j⟩;simp
      right_inv := by rintro ⟨i,j,k⟩;simp }
  exact v.rename e

theorem outer_ten (v : Ten.Verified N) (w : ExactAll n) (size : jetLength n ≤ tri N) :
    ExactAll (allOrders (J:=fun _ : Fin 10 => α) (fun _ => n)) := by
  obtain ⟨k,hk⟩ := critical_exists (jetLength n)
  have g : k ≤ N := by
    by_contra! e
    exact (tri_mono (Nat.succ_le_of_lt e)).not_gt
      (by rw [tri_step];have := hk.1.trans size;omega)
  intro d
  rw [← genericExact_iff_primeTest (K:=ℚ)]
  apply uniform_blocks n d k hk ⟨w k,fun _ => w (k+1)⟩ (v.generic ℚ g d)
  intro lt
  apply v.generic ℚ
  by_contra! h
  exact lt.not_ge (size.trans (tri_mono (by omega)))

theorem ten_copies (v : Ten.Verified N) (w : ExactAll n) (r : ℕ)
    (size : 10^r * jetLength n ≤ tri N) : ExactAll (copies (10^(r+1)) n) := by
  induction r with
  | zero =>
    rw [pow_succ']
    refine combine_copies (outer_ten v (single_copy w) ?_)
    rw [length_copies]
    exact size
  | succ r ih =>
    have b : 10^r * jetLength n ≤ tri N := by
      rw [pow_succ',mul_assoc] at size
      omega
    rw [pow_succ']
    refine combine_copies (outer_ten v (ih b) ?_)
    rwa [length_copies]


theorem scaled_copies (w : ExactAll (copies a n)) (j : ℕ) :
    ExactAll (copies (9^j*a) n) := by
  induction j with
  | zero => rw [pow_zero,one_mul];exact w
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact combine_copies (nine.copies ih)

theorem repeat_pattern (v : Ten.Verified N) (w : ExactAll n) (r j : ℕ)
    (size : 10^r * jetLength n ≤ tri N) :
    ExactAll (copies (9^j*10^(r+1)) n) :=
  scaled_copies (ten_copies v w r size) j

theorem flatten (v : ExactAll (copies a (fun _ : Fin b => m))) :
    ExactAll (fun _ : Fin (a*b) => m) := by
  let e : Fin (a*b) ≃ Fin a × Fin b := Fintype.equivOfCardEq (by simp)
  exact v.rename e

theorem decimal (v : Ten.Verified N) (r : ℕ)
    (size : 10^r * tri m ≤ tri N) :
    ExactAll (fun _ : Fin (10^(r+1)) => m) := by
  have a : tri m ≤ tri N :=
    (Nat.le_mul_of_pos_left _ (show 0 < 10^r by positivity)).trans size
  have hm : m ≤ N := by
    by_contra! b
    have := tri_mono (Nat.succ_le_of_lt b)
    rw [tri_step] at this
    omega
  cases r with
  | zero => exact v m hm
  | succ r =>
    rw [pow_succ]
    refine flatten (ten_copies v (v m hm) r ?_)
    rwa [TenSmall.length_eq,← mul_assoc,← pow_succ]

theorem decimal_scaled (v : Ten.Verified N) (r j : ℕ) (size : 10^r * tri m ≤ tri N) :
    ExactAll (fun _ : Fin (9^j*10^(r+1)) => m) :=
  scaled (decimal v r size) j

end
end EPI.Blocks
