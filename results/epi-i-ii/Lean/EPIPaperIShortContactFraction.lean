import EPIPaperICrossingProfiles
import Mathlib.Tactic.Ring

/-! A speed for the arc alone, with a short denominator. The
analytic speed can be kept for all other purposes. -/
namespace EPI.Incidence.Coble.ShortContact
noncomputable section
set_option autoImplicit false
variable {F : ℕ → ℕ} {a b p q P Q : ℕ}

def Inside (F : ℕ → ℕ) (b p q : ℕ) : Prop :=
  0 < q ∧ ∀ j, 0 < j → j ≤ b →
    F j * q < p*j ∧ p*j < (F j + 1) * q

theorem original (cop : p.Coprime q) (big : b < q) :
    Inside (fun j => p*j/q) b p q := by
  have hq : 0 < q := by omega
  refine ⟨hq,fun j hj le => ⟨?_, (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)⟩⟩
  apply lt_of_le_of_ne (Nat.div_mul_le_self _ _)
  intro e
  have dv : q ∣ p*j := ⟨_, e.symm.trans (Nat.mul_comm _ _)⟩
  have r := Nat.le_of_dvd hj (cop.symm.dvd_of_dvd_mul_left dv)
  omega

theorem Inside.div (h : Inside F b p q) {j : ℕ} (hj : 0 < j) (le : j ≤ b) :
    p*j/q = F j :=
  Nat.div_eq_of_lt_le (h.2 j hj le).1.le (h.2 j hj le).2

theorem Inside.big (h : Inside F b p q) : b < q := by
  by_contra! le
  have e := h.div h.1 le
  rw [Nat.mul_div_cancel _ h.1] at e
  exact (h.2 q h.1 le).1.ne (congrArg (· * q) e.symm)

theorem Inside.num (h : Inside F b p q) (hb : 0 < b) : 0 < p := by
  have k := (h.2 1 (by decide) hb).1
  simpa only [Nat.mul_one] using (Nat.zero_le _).trans_lt k

theorem Inside.cross (h : Inside F b p q) {i j : ℕ} (hi : 0 < i) (li : i ≤ b)
    (hj : 0 < j) (lj : j ≤ b) : F i * j < (F j + 1) * i := by
  apply Nat.lt_of_mul_lt_mul_right
  calc
    F i * j * q = F i * q * j := by ring
    _ < p*i*j := Nat.mul_lt_mul_of_pos_right (h.2 i hi li).1 hj
    _ = p*j*i := by ring
    _ < (F j + 1)*q*i := Nat.mul_lt_mul_of_pos_right (h.2 j hj lj).2 hi
    _ = (F j + 1)*i*q := by ring

variable {l r j A B C : ℕ}

/-- Clearing fractions avoids any use of a Farey sequence library. -/
theorem denom (det : B*l = A*r+1) (lo : A*j < C*l) (hi : C*r < B*j) :
    l+r ≤ j := by
  have k := Nat.add_le_add (Nat.mul_le_mul_right r lo) (Nat.mul_le_mul_right l hi)
  change (A*j+1)*r + (C*r+1)*l ≤ C*l*r+B*j*l at k
  apply Nat.le_of_add_le_add_left (a:=A*r*j+C*r*l)
  calc
    _ = (A*j+1)*r+(C*r+1)*l := by ring
    _ ≤ C*l*r+B*j*l := k
    _ = C*r*l+B*l*j := by ring
    _ = _ := by rw [det];ring

theorem Inside.split (h : Inside F b p q) (hl : 0 < l) (hr : 0 < r)
    (s : l+r ≤ b) (det : (F r+1)*l = F l*r+1) :
    F (l+r) = F l + (F r+1) ∨ F (l+r)+1 = F l+(F r+1) := by
  have a := h.cross hl (by omega : l ≤ b) (by omega : 0 < l+r) s
  have c := h.cross (by omega : 0 < l+r) s hr (by omega : r ≤ b)
  have lo : F l+(F r+1) ≤ F (l+r)+1 := by
    apply Nat.le_of_mul_le_mul_right _ hl
    rw [Nat.add_mul,det]
    rw [Nat.mul_add] at a
    omega
  have hi : F (l+r) ≤ F l+(F r+1) := by
    apply Nat.le_of_mul_le_mul_right _ hr
    rw [Nat.add_mul]
    rw [Nat.mul_add,det] at c
    omega
  omega

/-- Bounded Stern–Brocot descent. The current endpoints are attained
bounds, so the next index is exactly the sum of their denominators. -/
theorem Inside.adjacent {l r : ℕ} (h : Inside F b p q) (hl : 0 < l) (bl : l ≤ b)
    (hr : 0 < r) (br : r ≤ b) (det : (F r+1)*l = F l*r+1) :
    ∃ i j, 0 < i ∧ i ≤ b ∧ 0 < j ∧ j ≤ b ∧
      (F j+1)*i = F i*j+1 ∧ b < i+j := by
  by_cases s : l+r ≤ b
  · have pos : 0 < l+r := by omega
    rcases h.split hl hr s det with e|e
    · exact h.adjacent pos s hr br (by
        rw [e,Nat.mul_add,det,Nat.add_mul (F l)]
        omega)
    · exact h.adjacent hl bl pos s (by
        rw [e,Nat.add_mul,det,Nat.mul_add]
        omega)
  exact ⟨l,r,hl,bl,hr,br,det,by omega⟩
termination_by b+b-(l+r)
decreasing_by all_goals omega

theorem Inside.ends (h : Inside F b p q) (hl : 0 < l) (bl : l ≤ b)
    (hr : 0 < r) (br : r ≤ b) (det : (F r+1)*l = F l*r+1) (s : b < l+r) :
    Inside F b (F l+(F r+1)) (l+r) := by
  refine ⟨by omega,fun j hj bj => ?_⟩
  have a : F j * l ≤ F l * j := by
    by_contra! n
    exact (s.not_ge ((denom det n (h.cross hj bj hr br)).trans bj))
  have c : (F r + 1)*j ≤ (F j + 1)*r := by
    by_contra! n
    exact (s.not_ge ((denom det (h.cross hl bl hj bj) n).trans bj))
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_add]
  exact ⟨Nat.add_lt_add_of_le_of_lt a (h.cross hj bj hr br),
    Nat.add_lt_add_of_lt_of_le (h.cross hl bl hj bj) c⟩

theorem Inside.mediant (h : Inside F b p q) (hb : 0 < b) :
    ∃ l r : ℕ, 0 < l ∧ l ≤ b ∧ 0 < r ∧ r ≤ b ∧
      (F r+1)*l = F l*r+1 ∧
      Inside F b (F l + (F r+1)) (l+r) ∧
      ∀ P Q, Inside F b P Q → l+r ≤ Q := by
  obtain ⟨l,r,hl,bl,hr,br,e,s⟩ := h.adjacent (by decide : 0 < 1) hb (by decide : 0 < 1) hb
    (by simp)
  refine ⟨l,r,hl,bl,hr,br,e,h.ends hl bl hr br e s,fun P Q u => ?_⟩
  exact denom e (u.2 l hl bl).1 (u.2 r hr br).2

theorem coprime (det : B*l = A*r+1) : (A+B).Coprime (l+r) := by
  let d := Nat.gcd (A+B) (l+r)
  have h : d ∣ (A+B)*l := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have k : d ∣ A*(l+r) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  rw [Nat.add_mul,det,← Nat.add_assoc,← Nat.mul_add] at h
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right k).mp h)

theorem short (h : Inside F b p q) (hb : 0 < b) :
    ∃ P Q : ℕ, 0 < P ∧ P.Coprime Q ∧ b < Q ∧ Q ≤ 2*b ∧ Inside F b P Q ∧
      ∀ c d, Inside F b c d → Q ≤ d := by
  obtain ⟨l,r,_,bl,_,br,e,m,least⟩ := h.mediant hb
  exact ⟨_,_,m.num hb,coprime e,m.big,by omega,m,least⟩

end
end EPI.Incidence.Coble.ShortContact
