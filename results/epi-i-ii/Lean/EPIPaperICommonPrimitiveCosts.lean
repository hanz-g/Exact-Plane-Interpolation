import EPIPaperICommonPellObstructions

/-! Every nonconstant attainable length at a given total has a primitive realization -/

namespace EPI.TenTotals
section
set_option autoImplicit false
open BiranII Finset
variable {d b t S T : ℕ} {q : Fin 10 → ℕ}

section
/-! Four squares with the first root even and a primitive pair test -/
def Primitive (q : Fin 10 → ℕ) : Prop := ∀ n : ℕ, (∀ i,n ∣ q i) → n = 1

theorem odd_mod_four (n : ℕ) (p : ¬ 2 ∣ n) : n^2%4 = 1 := by
  rw [Nat.pow_mod]
  rcases (show n%4=1 ∨ n%4=3 by omega) with h|h <;> rw [h]

theorem first_even (t : ℕ) :
    ∃ i j k l : ℕ, i^2+j^2+k^2+l^2 = t ∧ 2 ∣ i := by
  by_cases e : 4 ∣ t
  · obtain ⟨n,rfl⟩ := e
    obtain ⟨i,j,k,l,u⟩ := Nat.sum_four_squares n
    exact ⟨2*i,2*j,2*k,2*l,by rw [← u];ring,dvd_mul_right _ _⟩
  obtain ⟨i,j,k,l,u⟩ := Nat.sum_four_squares t
  by_cases a : 2 ∣ i
  · exact ⟨i,j,k,l,u,a⟩
  by_cases b : 2 ∣ j
  · exact ⟨j,i,k,l,by omega,b⟩
  by_cases c : 2 ∣ k
  · exact ⟨k,i,j,l,by omega,c⟩
  refine ⟨l,i,j,k,by omega,?_⟩
  by_contra f
  have x := odd_mod_four _ a
  have y := odd_mod_four _ b
  have z := odd_mod_four _ c
  have w := odd_mod_four _ f
  omega

theorem even_cost (h : t ≤ b^2) :
    ∃ i j k l : ℕ, i ≤ b ∧ j ≤ b ∧ k ≤ b ∧ l ≤ b ∧
      i^2+j^2+k^2+l^2=t ∧ 2 ∣ i := by
  obtain ⟨i,j,k,l,u,e⟩ := first_even t
  have g (a : ℕ) (p : a^2 ≤ t) : a ≤ b :=
    le_of_not_gt fun y => (Nat.pow_lt_pow_left y (by decide : (2:ℕ)≠0)).not_ge (p.trans h)
  exact ⟨i,j,k,l,g i (by omega),g j (by omega),g k (by omega),g l (by omega),u,e⟩

theorem primitive_test {n i : ℕ} (q : i ≤ b+1) (u : 2 ∣ i)
    (x : n ∣ b+1+i) (y : n ∣ b+1-i) (z : n ∣ b) : n=1 := by
  have f := Nat.dvd_sub (dvd_add x y) (dvd_add z z)
  rw [show b+1+i+(b+1-i)-(b+b) = 2 by omega] at f
  have k := Nat.le_of_dvd (by decide : 0<2) f
  interval_cases n <;> omega

theorem primitive_move {i j k l : ℕ} (q : i ≤ S/10) (u : 2 ∣ i)
    (v : S%10 ≠ 0) : Primitive (move S i j k l) := by
  intro n h
  have z : n ∣ S/10 := h 9
  by_cases f : 2 ≤ S%10
  · have e : level S 2 = S/10+1 := by unfold level;split <;> omega
    have x : n ∣ level S 2+i := h 0
    have y : n ∣ level S 2-i := h 1
    rw [e] at x y
    exact primitive_test (by omega) u x y z
  have b : n ∣ S/10+S%10%2 := h 8
  have w := Nat.dvd_sub b z
  rw [show S/10+S%10%2-S/10=1 by omega] at w
  exact Nat.eq_one_of_dvd_one w
end

section
/-! All attainable nonconstant lengths admit a primitive list at the same total -/
theorem primitive_centered {i j k l : ℕ} (a : 0 < b) (e : 2 ∣ i) :
    Primitive (paired b b b b (b+1) (b-1) i j k l) := by
  intro n h
  have x : n ∣ b+i := h 0
  have y : n ∣ b+1 := h 8
  have z : n ∣ b-1 := h 9
  have f := Nat.dvd_sub y z
  rw [show b+1-(b-1) = 2 by omega] at f
  have k := Nat.le_of_dvd (by decide : 0<2) f
  interval_cases n <;> omega

theorem off_center (e : 0 < t) (k : t ≤ b^2) :
    ∃ q : Fin 10 → ℕ, (∑ i,q i) = 10*b ∧ jetLength q = 10*tri b+t ∧ Primitive q := by
  have p : 0 < b := Nat.pos_of_ne_zero (by rintro rfl;norm_num at k;omega)
  obtain ⟨i,j,z,l,a,u,v,h,f,m⟩ := even_cost (t:=t-1) (b:=b) (by omega)
  obtain ⟨g,r⟩ := changes (b+1) (b-1) a u v h
  refine ⟨_,g.trans (by omega),r.trans ?_,primitive_centered p m⟩
  have w := transfer b 1 p
  simp [paired,jetLength,Fin.sum_univ_succ]
  omega

theorem primitive_cost (S t : ℕ) (h : t ≤ (S/10)^2) (k : S%10 = 0 → 0 < t) :
    ∃ q : Fin 10 → ℕ, (∑ i,q i) = S ∧ jetLength q = cost S+t ∧ Primitive q := by
  by_cases z : S%10 = 0
  · obtain ⟨q,a,b,c⟩ := off_center (k z) h
    exact ⟨q,by omega,by rw [cost,z,zero_mul,add_zero];exact b,c⟩
  obtain ⟨i,j,l,m,a,b,c,e,f,r⟩ := even_cost h
  obtain ⟨x,y⟩ := move_total a b c e
  rw [move_cost,f] at y
  exact ⟨_,x,y,primitive_move a r z⟩

theorem primitive_iff (p : 3*d ≤ S) (a : T ≤ d^2) (g : S^2 < 10*T) :
    (∃ q : Fin 10 → ℕ, (∑ i,q i) = S ∧ (∑ i,q i^2) = T ∧ Primitive q) ↔
      (∃ q : Fin 10 → ℕ, (∑ i,q i) = S ∧ (∑ i,q i^2) = T) := by
  constructor
  · rintro ⟨q,x,y,_⟩
    exact ⟨q,x,y⟩
  intro f
  obtain ⟨x,y⟩ := (square_iff p a).mp f
  have c := min_square S
  obtain ⟨t,w⟩ : ∃ t, T = lowSquare S+2*t := ⟨(T-lowSquare S)/2,by omega⟩
  have k : S%10=0 → 0 < t := by
    intro e
    have u := residue S
    rw [e,zero_mul,add_zero] at u
    omega
  obtain ⟨q,u,b,m⟩ := primitive_cost S t (by have := square_room p;omega) k
  exact ⟨q,u,by have := twice_length q;omega,m⟩
end

end
end EPI.TenTotals
