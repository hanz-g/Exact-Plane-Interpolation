import EPIPaperICommonShortContactBounds094

/-!
An arc preserving both tests and the full speed inequalities (Paper I, §3).
When the first mediant fails the half-integer cut, that cut and the right
endpoint already have determinant one. The new bound 3b - 4 is attained
for every b = 8n + 9.
-/

namespace EPI.Incidence.Coble.ShortContact
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.TwoWeights

variable {F : ℕ → ℕ} {a b p q l r B M T : ℕ}

/-- The half cut is between the first mediant and the right endpoint.
The integer determinant is positive and at most 2b/T < 2. -/
private theorem half_det (big : b < T) (e : B*T = M*r+1)
    (bad : M*(2*b) ≤ a*T) (right : a*r < B*(2*b)) :
    B*(2*b) = a*r+1 := by
  by_contra nr
  have hh : a*r+2 ≤ B*(2*b) := by omega
  have h : a*r*T + 2*T ≤ a*r*T + 2*b := calc
    _ = (a*r+2)*T := by ring
    _ ≤ B*(2*b)*T := Nat.mul_le_mul_right T hh
    _ = B*T*(2*b) := by ring
    _ = M*(2*b)*r + 2*b := by rw [e]; ring
    _ ≤ a*T*r + 2*b := Nat.add_le_add (Nat.mul_le_mul_right r bad) le_rfl
    _ = _ := by ring
  omega

/-- An odd half cut cannot force the right denominator past b-4. -/
private theorem right_bound (e : B*(2*b) = a*r+1)
    (left : r < B*3) (right : B*2 ≤ r) (br : r ≤ b)
    (odd : a = 2*F b + 1) : r+4 ≤ b := by
  by_contra! lt
  have u : 0 < B := by omega
  have low : 2*B*r ≤ a*r+1 := by
    rw [← e,show 2*B*r = B*(2*r) by ring]
    exact Nat.mul_le_mul_left B (by omega)
  have high : a*r+1 ≤ 2*B*r+6*B := by
    rw [← e,show 2*B*r+6*B = B*(2*(r+3)) by ring]
    exact Nat.mul_le_mul_left B (by omega)
  have odd' : a = 2*B+1 := by
    by_cases h : a < 2*B
    · have k := Nat.mul_le_mul_right r h
      change (a+1)*r ≤ _ at k
      rw [Nat.add_mul,Nat.one_mul] at k
      omega
    by_cases j : 2*B+3 ≤ a
    · have k := Nat.mul_le_mul_right r j
      rw [Nat.add_mul] at k
      omega
    omega
  rw [odd',Nat.add_mul,Nat.one_mul] at e
  by_cases h : b ≤ r+1
  · have k := Nat.mul_le_mul_left B (show 2*b ≤ 2*(r+1) by omega)
    rw [show B*(2*(r+1)) = 2*B*r+2*B by ring] at k
    omega
  have k := Nat.mul_le_mul_left B (show 2*(r+2) ≤ 2*b by omega)
  rw [show B*(2*(r+2)) = 2*B*r+4*B by ring] at k
  omega


private theorem below {c d i j e f : ℕ} (x : c*j < i*d) (y : i*f ≤ e*j)
    (hf : 0 < f) : c*f < e*d := by
  apply Nat.lt_of_mul_lt_mul_right
  calc
    c*f*j = c*j*f := by ring
    _ < i*d*f := Nat.mul_lt_mul_of_pos_right x hf
    _ = i*f*d := by ring
    _ ≤ e*j*d := Nat.mul_le_mul_right d y
    _ = e*d*j := by ring

/-- Minimize the denominator inside the prescribed floor interval after
intersecting with the open half cut. If the first mediant fails, take the mediant of the half cut and the right endpoint. -/
theorem Inside.shortest_half (h : Inside F b p q) (hb : 4 ≤ b)
    (lo : q < p*3) (hi : p*2 < q) (half : a*q < 2*(p*b)) :
    ∃ P Q : ℕ, Inside F b P Q ∧ P.Coprime Q ∧ a*Q < 2*(P*b) ∧
      Q+4 ≤ 3*b ∧ (2 ∣ a → Q ≤ 2*b) ∧
      ∀ c d, Inside F b c d → a*d < 2*(c*b) → Q ≤ d := by
  obtain ⟨l,r,hl,bl,hr,br,e,m,least⟩ := h.mediant (by omega)
  by_cases ok : a*(l+r) < 2*((F l+(F r+1))*b)
  · exact ⟨_,_,m,coprime e,ok,by omega,by omega,fun c d g _ => least c d g⟩
  have big := m.big
  have odd := h.lost m (by omega) half (le_of_not_gt ok)
  have high (j : ℕ) (hj : 0 < j) (bj : j ≤ b) :
      (F r+1)*j ≤ (F j+1)*r := by
    by_contra! n
    exact big.not_ge ((denom e (h.cross hl bl hj bj) n).trans bj)
  have lhalf : a*q < p*(2*b) := by rwa [show p*(2*b) = 2*(p*b) by ring]
  have rhalf (j : ℕ) (hj : 0 < j) (bj : j ≤ b) :
      a*j < (F j+1)*(2*b) :=
    below lhalf (h.2 j hj bj).2.le hj
  have det : (F r+1)*(2*b) = a*r+1 := by
    apply half_det (M:=F l+(F r+1)) big _ _ (rhalf r hr br)
    · rw [Nat.mul_add,e,Nat.add_mul (F l) (F r+1)]
      omega
    · rw [show (F l+(F r+1))*(2*b) = 2*((F l+(F r+1))*b) by ring]
      exact le_of_not_gt ok
  have z : F 2 < 1 := Nat.lt_of_mul_lt_mul_right
    ((h.2 2 (by decide) (by omega)).1.trans (by simpa using hi : p*2 < 1*q))
  have k := high 2 (by decide) (by omega)
  rw [show F 2 = 0 by omega,zero_add,one_mul] at k
  have w : r < (F r+1)*3 := by
    have c : 1*q < p*3 := by simpa using lo
    have lower : 1 < F 3+1 :=
      Nat.lt_of_mul_lt_mul_right (c.trans (h.2 3 (by decide) (by omega)).2)
    simpa using (Nat.mul_le_mul_right r (show 1 ≤ F 3 by omega)).trans_lt
      (h.cross (by decide : 0 < 3) (by omega) hr br)
  have rd := right_bound det w k br odd
  have f : Inside F b (a+(F r+1)) (2*b+r) := by
    refine ⟨by omega,fun j hj bj => ?_⟩
    have u : F j*(2*b) < a*j := by
      have y : (F l+(F r+1))*(2*b) ≤ a*(l+r) := by
        rw [show (F l+(F r+1))*(2*b) = 2*((F l+(F r+1))*b) by ring]
        exact le_of_not_gt ok
      exact below (m.2 j hj bj).1 y (by omega)
    rw [Nat.mul_add,Nat.add_mul,Nat.mul_add]
    exact ⟨Nat.add_lt_add u (h.cross hj bj hr br),
      Nat.add_lt_add_of_lt_of_le (rhalf j hj bj) (high j hj bj)⟩
  refine ⟨_,_,f,coprime det,?_,by omega,by omega,?_⟩
  · rw [show 2*((a+(F r+1))*b) = (a+(F r+1))*(2*b) by ring,
      Nat.add_mul,det,Nat.mul_add]
    omega
  · intro c d g good
    exact denom det (by rwa [show c*(2*b) = 2*(c*b) by ring]) (g.2 r hr br).2


/-- All the speed inequalities in the manuscript. -/
def FullSpeed (a b p q : ℕ) : Prop :=
  q < p*3 ∧ p*2 < q ∧ b < q ∧ a*q < 2*(p*b) ∧ p*b < (a-1)*q

theorem FullSpeed.four (v : FullSpeed a b p q) : 4 ≤ b := by
  obtain ⟨_,hi,_,half,cap⟩ := v
  have k : a < 2*(a-1) := by
    apply Nat.lt_of_mul_lt_mul_right
    exact half.trans (by rw [Nat.mul_assoc];exact Nat.mul_lt_mul_of_pos_left cap (by decide))
  have t : a < b := by
    apply Nat.lt_of_mul_lt_mul_right
    exact half.trans (by
      rw [show 2*(p*b) = p*2*b by ring,Nat.mul_comm b q]
      exact Nat.mul_lt_mul_of_pos_right hi (by
        by_contra! hb
        rw [show b = 0 by omega,Nat.mul_zero,Nat.mul_zero] at half
        omega))
  omega

/-- Shortest denominator respecting all the original strict speed bounds.
The cutoff 3b-4 is sharp. For even a, the ordinary bound 2b suffices. -/
theorem shortest_speed (cop : p.Coprime q) (v : FullSpeed a b p q) :
    ∃ P Q : ℕ, 0 < P ∧ P.Coprime Q ∧ FullSpeed a b P Q ∧
      Inside (fun j => p*j/q) b P Q ∧
      Q+4 ≤ 3*b ∧ (2 ∣ a → Q ≤ 2*b) ∧
      (∀ c d, Inside (fun j => p*j/q) b c d → a*d < 2*(c*b) → Q ≤ d) ∧
      max (Q*a) (P*b) = Q*a ∧ max (Q*a) (P*b) ≤ (3*b-4)*a ∧
      (∀ i, order q p a b i = order Q P a b i) ∧
      (∀ j, order p q b a j = order P Q b a j) := by
  have hb := v.four
  obtain ⟨lo,hi,big,half,cap⟩ := v
  have h := original cop big
  obtain ⟨P,Q,g,red,n,c,ev,m⟩ := h.shortest_half hb lo hi half
  obtain ⟨u,w,t⟩ := h.speed g (by omega) lo hi cap
  have e : max (Q*a) (P*b) = Q*a := by
    apply max_eq_left
    rw [Nat.mul_comm Q]
    exact t.le.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  exact ⟨P,Q,g.num (by omega),red,⟨u,w,g.big,n,t⟩,g,c,ev,m,e,
    e.le.trans (Nat.mul_le_mul_right _ (by omega)),h.profiles g a⟩



/-- For admissible speeds there is no loss to the truncation in the slow
profile. Its equality alone recovers all b floor values. -/
theorem FullSpeed.inside_of_slow {c d : ℕ} (cop : p.Coprime q)
    (v : FullSpeed a b p q) (red : c.Coprime d) (w : FullSpeed a b c d)
    (slow : ∀ j, order p q b a j = order c d b a j) :
    Inside (fun j => p*j/q) b c d := by
  have h := original cop v.2.2.1
  have g := original red w.2.2.1
  refine ⟨g.1,fun j hj bj => ?_⟩
  have bound : p*j/q < a := by
    apply (Nat.div_lt_iff_lt_mul h.1).mpr
    exact ((Nat.mul_le_mul_left p bj).trans_lt v.2.2.2.2).trans_le
      (Nat.mul_le_mul_right q (Nat.sub_le _ _))
  have k := slow (b-j)
  unfold order at k
  rw [Nat.sub_sub_self bj] at k
  have eq : p*j/q = c*j/d := by omega
  dsimp only
  rw [eq]
  exact g.2 j hj bj

/-- The shortest admissible arc for the slow profile simultaneously
minimizes the required order among arcs preserving both profiles. -/
theorem shortest_profiles (cop : p.Coprime q) (v : FullSpeed a b p q) :
    ∃ P Q : ℕ, P.Coprime Q ∧ FullSpeed a b P Q ∧
      (∀ i, order q p a b i = order Q P a b i) ∧
      (∀ j, order p q b a j = order P Q b a j) ∧
      Q+4 ≤ 3*b ∧ (2 ∣ a → Q ≤ 2*b) ∧ max (Q*a) (P*b) ≤ (3*b-4)*a ∧
      ∀ c d, c.Coprime d → FullSpeed a b c d →
        (∀ j, order p q b a j = order c d b a j) →
          Q ≤ d ∧ max (Q*a) (P*b) ≤ max (d*a) (c*b) := by
  obtain ⟨P,Q,_,red,t,_,u,e,m,z,f,x,y⟩ := shortest_speed cop v
  refine ⟨P,Q,red,t,x,y,u,e,f,fun c d r w s => ?_⟩
  have k := m c d (v.inside_of_slow cop r w s) w.2.2.2.1
  exact ⟨k,z.le.trans ((Nat.mul_le_mul_right a k).trans (le_max_left _ _))⟩

/-- An infinite family where the new denominator cannot be decreased.
Its right endpoint is (3n+2)/(8n+5) and the half cut is (6n+7)/(16n+18). -/
theorem sharp_speed (n : ℕ) :
    let a := 6*n+7
    let b := 8*n+9
    let p := 9*n+9
    let q := 24*n+23
    p.Coprime q ∧ FullSpeed a b p q ∧ q+4 = 3*b ∧
    ∀ c d, Inside (fun j => p*j/q) b c d → a*d < 2*(c*b) → 3*b-4 ≤ d := by
  let a := 6*n+7
  let b := 8*n+9
  let p := 9*n+9
  let q := 24*n+23
  let B := 3*n+2
  let r := 8*n+5
  have e : B*(2*b) = a*r+1 := by dsimp [a,b,B,r]; ring
  have t : q = 2*b+r := by dsimp [q,b,r]; omega
  have w : p = a+B := by dsimp [p,a,B]; omega
  have red : p.Coprime q := by rw [w,t];exact coprime e
  have v : FullSpeed a b p q := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · dsimp [p,q]; omega
    · dsimp [p,q]; omega
    · dsimp [b,q]; omega
    · rw [show 2*(p*b) = p*(2*b) by ring,w,t,Nat.add_mul a B,e,Nat.mul_add a (2*b) r]
      omega
    · have k : p*2 < q := by dsimp [p,q]; omega
      have i : b ≤ 2*(a-1) := by dsimp [a,b]; omega
      exact (Nat.mul_le_mul_left p i).trans_lt (by
        rw [← Nat.mul_assoc,Nat.mul_comm (a-1)]
        exact Nat.mul_lt_mul_of_pos_right k (by dsimp [a]; omega))
  have h := original red v.2.2.1
  have u : p*r < B*q := by
    rw [w,t,Nat.add_mul a B,Nat.mul_add B (2*b) r,e]
    omega
  refine ⟨red,v,by omega,?_⟩
  intro c d g s
  have hr : 0 < r := by dsimp [r]; omega
  have br : r ≤ b := by dsimp [r,b]; omega
  have k : p*r/q < B := Nat.lt_of_mul_lt_mul_right ((h.2 r hr br).1.trans u)
  have bound : c*r < B*d := (g.2 r hr br).2.trans_le (Nat.mul_le_mul_right d k)
  have first : a*d < c*(2*b) := by rw [show c*(2*b) = 2*(c*b) by ring]; exact s
  have last := denom e first bound
  dsimp [b,r] at last
  omega

/-- In the manuscript's odd example the first valid speed after imposing
the half cut is 9/23, compared with 5/13 for the profiles alone. -/
theorem odd_optimum :
    FullSpeed 7 9 9 23 ∧ Nat.Coprime 9 23 ∧ Inside (fun j => 39*j/100) 9 9 23 ∧
    (∀ c d, Inside (fun j => 39*j/100) 9 c d → 7*d < 2*(c*9) → 23 ≤ d) ∧
    (∀ i, order 100 39 7 9 i = order 23 9 7 9 i) ∧
    (∀ j, order 39 100 9 7 j = order 9 23 9 7 j) := by
  have h := original (p:=39) (q:=100) (b:=9) (by decide) (by decide)
  have v : FullSpeed 7 9 9 23 := (sharp_speed 0).2.1
  have e : Inside (fun j => 39*j/100) 9 9 23 := by
    have w := original (p:=9) (q:=23) (b:=9) (by decide) (by decide)
    refine ⟨w.1,fun j pos le => ?_⟩
    have eq : 39*j/100 = 9*j/23 :=
      (by decide : ∀ t : Fin 10, 39*t.val/100 = 9*t.val/23) ⟨j,by omega⟩
    dsimp only
    rw [eq]
    exact w.2 j pos le
  refine ⟨v,by decide,e,fun c d g t => ?_,h.profiles e 7⟩
  exact denom (l:=18) (r:=5) (A:=7) (B:=2) (by decide)
    (by rw [show c*18 = 2*(c*9) by ring]; exact t) (g.2 5 (by decide) (by decide)).2

end
end EPI.Incidence.Coble.ShortContact
