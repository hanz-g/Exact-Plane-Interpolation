import EPIPaperICommonWideSeries

/-! I, §7.2. Weighted endpoint inequalities and consecutive pairing for the lower test. -/

namespace EPI.Moment.Rotation.LowerTest
noncomputable section
set_option autoImplicit false
open Finset EPI.Moment.Line

section
/-! Use the first and last misses at a level and pair consecutive indices between them. -/
variable {R T : ℕ → ℤ} {p : ℤ} {l u n h J : ℕ}

/-- A deficit can be confined to the interval from the first failure
to the last. The suffix length h for the fourth pole is the allowance
for the number of failures in that whole interval. -/
theorem isolate (m : Decreasing (n+1) R)
    (w : above T 0 (n+1) p < above R 0 (n+1) p) :
    ∃ l u h J : ℕ, l ≤ u ∧ u ≤ n ∧ T l < p ∧ T u < p ∧
      h ≤ n ∧ p ≤ R (n-h) ∧ l+h+J = u+1 ∧ 0 < J ∧ above T l (u+1) p < J := by
  let c := above R 0 (n+1) p
  have z : c ≤ n+1 := by simpa using bound R 0 (n+1) p
  have wc : above T 0 (n+1) p < c := w
  have cp : 0 < c := by omega
  have f : p ≤ R (c-1) := by
    by_contra! a
    have d := empty m a
    have v := cut (Nat.zero_le (c-1)) (show c-1 ≤ n+1 by omega) R p
    have b := bound R 0 (c-1) p
    change _ + _ = c at v
    omega
  let B := {i ∈ range (n+1) | T i < p}
  have ne : B.Nonempty := by
    by_contra e
    have a : above T 0 (n+1) p = n+1-0 := by
      apply full
      intro i _ k
      exact le_of_not_gt fun b => e ⟨i,mem_filter.mpr ⟨mem_range.mpr k,b⟩⟩
    omega
  let l := B.min' ne
  let u := B.max' ne
  have s := B.min'_mem ne
  have t := B.max'_mem ne
  have lu : l ≤ u := B.min'_le _ t
  have un : u ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp t).1)
  have left : above T 0 l p = l-0 := by
    apply full
    intro i _ k
    exact le_of_not_gt fun v => k.not_ge (B.min'_le _ (mem_filter.mpr
      ⟨mem_range.mpr (by omega),v⟩))
  have right : above T (u+1) (n+1) p = n+1-(u+1) := by
    apply full
    intro i y k
    exact le_of_not_gt fun v => (Nat.not_le.mpr y) (B.le_max' _ (mem_filter.mpr
      ⟨mem_range.mpr k,v⟩))
  have a := cut (Nat.zero_le l) (show l ≤ u+1 by omega) T p
  have d := cut (Nat.zero_le (u+1)) (show u+1 ≤ n+1 by omega) T p
  refine ⟨l,u,n+1-c,u+1-l-(n+1-c),lu,un,(mem_filter.mp s).2,(mem_filter.mp t).2,
    by omega,?_,by omega,by omega,by omega⟩
  rwa [show n-(n+1-c)=c-1 by omega]

/-- A block of 2J indices with no two consecutive failures contributes
at least J moments. -/
theorem adjacent (b : l+2*J ≤ u+1)
    (good : ∀ i, l ≤ i → i+1 < l+2*J → T i < p → p ≤ T (i+1)) :
    J ≤ above T l (u+1) p := by
  suffices y : J ≤ above T l (l+2*J) p by
    have := cut (show l ≤ l+2*J by omega) b T p
    omega
  clear b
  induction J with
  | zero => omega
  | succ j ih =>
    have x := ih (fun i d v => good i d (by omega))
    let k := l+2*j
    have z := cut (show l ≤ k by omega) (show k ≤ l+2*(j+1) by omega) T p
    have w := step (show k < l+2*(j+1) by omega) T p
    have y := step (show k+1 < l+2*(j+1) by omega) T p
    change j+1 ≤ above T l (l+2*(j+1)) p
    rw [← z,w,y]
    change j ≤ above T l k p at x
    by_cases t : p ≤ T k
    · rw [ite_eq_left t]
      omega
    have a := good k (by omega) (by omega) (lt_of_not_ge t)
    rw [ite_eq_left a]
    omega
end

section
/-! Cancellation on the graph and the two elementary phase inequalities. -/
variable {τ σ F D y S B x a s t i u : ℝ}

/-- Combine the two active lower bounds at any failure and at the last one.
The graph identity eliminates the coefficient of the first index. -/
theorem combine (w : σ < τ) (q : 0 < σ) (f : (τ-σ)*F = τ^2)
    (eq : (τ-σ)*(S-a) = τ*(D-y)+σ/2)
    (l : s ≤ D+(F-τ)*i+a) (r : 0 ≤ D-τ*u)
    (m : -(1/2) ≤ σ*(u-i)-y) :
    s+(σ*(u-i)-y) ≤ S := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr w)
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr w.le),
    mul_nonneg q.le r, mul_le_mul_of_nonneg_left m q.le,
    congrArg (fun x => x*i) f, eq]

/-- A short interval cannot contain both successive long-pole phases. -/
theorem separate (b : S < B) (c : B ≤ 1/2) (x : ℝ) (z : Int.fract x ≤ S) :
    S < Int.fract (x-B) := by
  have y := Int.fract_nonneg x
  have k : ⌊x-B⌋ < ⌊x⌋ := by
    rw [Int.floor_lt]
    unfold Int.fract at z
    linarith
  have h : ((⌊x-B⌋:ℤ):ℝ)+1 ≤ ⌊x⌋ := by exact_mod_cast (show ⌊x-B⌋+1 ≤ ⌊x⌋ by omega)
  unfold Int.fract at *
  linarith only [b,c,h,y]

/-- The special choice of phase only excludes the levels below half. -/
theorem eliminate (p : ℤ) (β : 0.49 < Int.fract x) (β' : Int.fract x < 1/2)
    (v : -(0.434) < (p:ℝ)-x) : 1/2 ≤ (p:ℝ)-x := by
  have m : ⌊x⌋ < p := by
    apply (Int.cast_lt (R := ℝ)).mp
    unfold Int.fract at β
    linarith
  have h : (⌊x⌋:ℝ)+1 ≤ p := by exact_mod_cast (show ⌊x⌋+1 ≤ p by omega)
  unfold Int.fract at β'
  linarith
end

section
/-! A no-wrap bound throughout the first 2J indices. -/
variable {σ S B y x : ℝ} {l u h J : ℕ}

/-- Throughout the short block the third phase never wraps, and its
increment cancels the change of the signed distance to the fourth pole. -/
theorem block (l' : l+h+J = u+1) (j : 0 < J) (s : 0 < σ)
    (m : S+σ < 1/2) (w : y ≤ σ*h)
    (v : -S ≤ y → 1/2 ≤ y)
    (d : Int.fract (x+σ*l)+(σ*(u-(l:ℝ))-y) ≤ S) :
    l+2*J ≤ u+1 ∧ ∀ i : ℕ, l ≤ i → i < l+2*J →
      -(1/2) ≤ σ*(u-(i:ℝ))-y ∧
      0 ≤ Int.fract (x+σ*i)+(σ*(u-(i:ℝ))-y) := by
  have e : (l:ℝ)+h+J = u+1 := by exact_mod_cast l'
  have jp : (1:ℝ) ≤ J := by exact_mod_cast j
  have a := mul_le_mul_of_nonneg_left jp s.le
  have b := congrArg (fun t => σ*t) e
  have c : 0 ≤ σ*(u-(l:ℝ))-y := by linarith only [a,b,w]
  have z := Int.fract_nonneg (x+σ*l)
  have t := v (by linarith only [z,d,mul_nonneg s.le (show (0:ℝ) ≤ u-(l:ℝ) by
    linarith only [e,jp,Nat.cast_nonneg (α:=ℝ) h])])
  have g : J < h := by
    have r : (J:ℝ) < h := by
      apply lt_of_mul_lt_mul_left _ s.le
      linarith only [t,m,z,d,b,w]
    exact_mod_cast r
  refine ⟨by omega,?_⟩
  intro i hi y'
  have il : (l:ℝ) ≤ i := by exact_mod_cast hi
  have k : (i:ℝ)+1 ≤ l+2*(J:ℝ) := by exact_mod_cast y'
  have k' := mul_le_mul_of_nonneg_left k s.le
  have g' : 0 ≤ σ*((i:ℝ)-l) := mul_nonneg s.le (sub_nonneg.mpr il)
  have ub : Int.fract (x+σ*l)+σ*((i:ℝ)-l) < 1 := by
    linarith only [m,z,d,b,k',w,s]
  refine ⟨by linarith only [m,z,d,b,k',w],?_⟩
  rw [show x+σ*(i:ℝ)=x+σ*l+σ*((i:ℝ)-l) by ring,← Int.fract_fract_add,
    Int.fract_eq_self.mpr ⟨add_nonneg z g',ub⟩]
  linarith only [z,c]
end

section
/-! Pair consecutive indices of the excess block, starting with the first miss. -/
variable {R T : ℕ → ℤ} {n : ℕ} {p : ℤ}
variable {σ τ F D a y B S x z : ℝ}

/-- At each integer level the two affine lower bounds for the required
orders suffice. The proof does not use their rounded values. -/
theorem compare (mon : Decreasing (n+1) R)
    (right : ∀ h ≤ n, p ≤ R (n-h) → y ≤ σ*h)
    (left : ∀ i ≤ n, T i < p →
      Int.fract (z-B*i)+Int.fract (x+σ*i) ≤ D+(F-τ)*i+a ∧ 0 ≤ D-τ*i)
    (w : σ < τ) (q : 0 < σ) (f : (τ-σ)*F = τ^2)
    (eq : (τ-σ)*(S-a) = τ*(D-y)+σ/2)
    (m : S+σ < 1/2) (b : S < B) (c : B ≤ 1/2)
    (v : -S ≤ y → 1/2 ≤ y) :
    above R 0 (n+1) p ≤ above T 0 (n+1) p := by
  by_contra! r
  obtain ⟨l,u,h,J,lu,un,tl,tu,hn,rh,e,j,low⟩ := isolate mon r
  have y' := right h hn rh
  have y₀ : y ≤ σ*(u-(l:ℝ)) := by
    refine y'.trans (mul_le_mul_of_nonneg_left ?_ q.le)
    rw [le_sub_iff_add_le]
    exact_mod_cast (show h+l ≤ u by omega)
  have g := combine w q f eq (left l (lu.trans un) tl).1 (left u un tu).2
    (by linarith only [y₀])
  have d := Int.fract_nonneg (z-B*l)
  obtain ⟨stop,point⟩ := block e j q m y' v (x:=x) (by linarith only [d,g])
  have small (i : ℕ) (li : l ≤ i) (hi : i < l+2*J) (t : T i < p) :
      Int.fract (z-B*i) ≤ S := by
    have ⟨lo,can⟩ := point i li hi
    have s := combine w q f eq (left i (by omega) t).1 (left u un tu).2 lo
    linarith only [s,can]
  apply low.not_ge
  refine adjacent stop ?_
  intro i li hi miss
  by_contra! fail
  have k := small (i+1) (by omega) hi fail
  rw [Nat.cast_add,Nat.cast_one,show z-B*((i:ℝ)+1)=z-B*i-B by ring] at k
  exact (separate b c _ (small i li (by omega) miss)).not_ge k
end

end
end EPI.Moment.Rotation.LowerTest
