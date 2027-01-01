import EPIPaperICommonLowerTestSlopeBox093

/-! I, Lemma 7.2. A rational graph parameter for the two phase ranges, avoiding all integral poles. -/

namespace EPI.Moment.Rotation.LowerTest
noncomputable section
set_option autoImplicit false
open Finset EPI.Moment.Line

section
/-! One parity argument in both cases of the fourth character. -/
variable {n : ℕ} {s x : ℝ}

/-- A single shifted lattice argument works for both the zero character and
any fourth character in the large phase regime. -/
theorem phase (o : Odd n) (p : 0 < s) (v : x = 0 ∨ 1 < (n:ℝ)*s) :
    ∃ (μ : ℤ) (u : ℝ), (μ=0 ∨ μ=1) ∧ 0 ≤ u ∧ u < (n:ℝ)*s ∧
      (n:ℝ)*s-1 ≤ u ∧ ∀ w : ℝ, u < w → w < u+0.02 →
      0.49 < Int.fract (x+((n:ℝ)*μ-w)/2) ∧ Int.fract (x+((n:ℝ)*μ-w)/2) < 1/2 := by
  have hn : 0 < n := o.pos
  have r : 0 < (n:ℝ)*s := by positivity
  let j := ⌈(n:ℝ)*s-2*x⌉-1
  have f : (j:ℝ) < (n:ℝ)*s-2*x := by
    unfold j
    push_cast
    linarith only [Int.ceil_lt_add_one ((n:ℝ)*s-2*x)]
  have g : (n:ℝ)*s-2*x ≤ j+1 := by
    unfold j
    push_cast
    linarith only [Int.le_ceil ((n:ℝ)*s-2*x)]
  have a : 0 ≤ 2*x+(j:ℝ) := by
    rcases v with e|e
    · have y : -1 < (j:ℝ) := by linarith only [g,e,r]
      have z : (-1:ℤ) < j := by exact_mod_cast y
      have t : (0:ℝ) ≤ j := by exact_mod_cast (show 0 ≤ j by omega)
      linarith only [t,e]
    · linarith only [g,e]
  have k : ∃ μ l : ℤ, (μ=0 ∨ μ=1) ∧ (n:ℤ)*μ-j = 2*l+1 := by
    obtain ⟨m,h⟩ := o
    by_cases y : j%2=1
    · exact ⟨0,(-j-1)/2,Or.inl rfl,by rw [mul_zero]; omega⟩
    exact ⟨1,((n:ℤ)-j-1)/2,Or.inr rfl,by rw [mul_one]; omega⟩
  obtain ⟨μ,l,t,e⟩ := k
  refine ⟨μ,2*x+j,t,a,by linarith only [f],by linarith only [g],?_⟩
  intro w l' h'
  have b := congrArg (fun z : ℤ => (z:ℝ)) e
  push_cast at b
  let q := x+((n:ℝ)*μ-w)/2
  have lq : 0.49 < q-l := by unfold q; linarith only [h',b]
  have hq : q-l < 1/2 := by unfold q; linarith only [l',b]
  have le : Int.fract q = q-l := by
    rw [← Int.fract_sub_intCast q l, Int.fract_eq_self.mpr
      ⟨by linarith only [lq],by linarith only [hq]⟩]
  change 0.49 < Int.fract q ∧ Int.fract q < 1/2
  rw [le]
  exact ⟨lq,hq⟩
end

section
/-! Motion of both slopes on the physical graph. -/
open Filter Topology

def sheet (r : Problem) (ξ t : ℝ) : Data :=
  ⟨r.n,r.b,r.e,r.ν,ξ,r.T,t,r.σ t⟩

structure Eligible (r : Problem) : Prop where
  size : 2 ≤ r.a
  even : 2 ∣ r.a
  lower : 2.37 ≤ r.base
  cap : r.T ≤ 2.5
  pos : 0 < r.σ r.base
  upper : r.σ r.base ≤ 1/15
  delta : r.δ r.base ≤ 0.84

namespace Eligible

variable {r : Problem} {x y : ℝ}

theorem odd (e : Eligible r) : Odd r.n := by
  have := e.size
  have := e.even
  unfold Problem.n
  exact ⟨(r.a-2)/2,by omega⟩

theorem count (e : Eligible r) : r.n+1=r.a := by
  have := e.size
  unfold Problem.n
  omega

theorem positive (e : Eligible r) : 0 < r.base := by linarith only [e.lower]

theorem speed (e : Eligible r) : 0 < (r.z:ℝ) := by
  have u := e.upper
  unfold Problem.σ at u
  exact pos_of_mul_pos_left (show 0 < (r.z:ℝ)*r.base^2 by linarith only [u,e.lower])
    (sq_nonneg _)

theorem graph (e : Eligible r) (t : ℝ) : (t-r.σ t)*r.T=t^2 := by
  unfold Problem.σ Problem.T
  field_simp [e.speed.ne']
  ring

theorem box (e : Eligible r) (ξ t : ℝ) : (sheet r ξ t).Box r.base (r.σ r.base) := by
  refine ⟨e.odd,?_,e.graph r.base,e.lower,e.cap,e.pos,e.upper,?_⟩
  · change (r.b:ℝ)=r.base*((r.n:ℝ)+1)
    have h : 0 < (r.a:ℝ) := by exact_mod_cast (show 0 < r.a by have := e.size; omega)
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,e.count,Problem.base,div_mul_cancel₀ _ h.ne']
  · change (r.e:ℝ)+(9-(r.base-r.σ r.base))*r.n/2 ≤ 0.84
    rw [← sub_add]
    exact e.delta

theorem Tgt (e : Eligible r) : r.base < r.T := by
  have u := e.pos
  unfold Problem.σ at u
  apply (lt_div_iff₀ e.speed).mpr
  apply lt_of_mul_lt_mul_left _ e.positive.le
  linarith only [u]

theorem motion (e : Eligible r) (l : r.base ≤ x) (m : x < y) (h : y < r.T) :
    r.σ y < r.σ x ∧ x+r.σ x < y+r.σ y := by
  have a : 1 < (y+x)*r.z := (div_lt_iff₀ e.speed).mp
    (show r.T < y+x by linarith only [e.cap,l,e.lower,m])
  have b : (y+x)*r.z < 2 := by
    have k := (lt_div_iff₀ e.speed).mp h
    linarith only [k,mul_lt_mul_of_pos_right m e.speed]
  unfold Problem.σ
  exact ⟨by linarith only [mul_pos (sub_pos.mpr m) (sub_pos.mpr a)],
    by linarith only [mul_pos (sub_pos.mpr m) (sub_pos.mpr b)]⟩

end Eligible
end

section
/-! The odd column count allows a simultaneous perturbation away from all the integral poles. -/
open Filter Topology

def Free (d : Data) := ∀ i < d.a, 0 < Int.fract (d.last i) ∧ ∀ j, 0 < Int.fract (d.left j i)

namespace Eligible

variable {r : Problem} {x y : ℝ}

theorem center_ne (e : Eligible r) (i : ℕ) : (i:ℝ)-r.n/2 ≠ 0 := by
  obtain ⟨k,h⟩ := e.odd
  have u : (2:ℝ)*i ≠ (r.n:ℝ) := by exact_mod_cast (show 2*i ≠ r.n by omega)
  intro m
  exact u (by linarith only [m])

theorem free (e : Eligible r) (l : r.base ≤ x) (ξ : ℝ) :
    ∀ᶠ y in 𝓝 x, x < y → y < r.T → Free (sheet r ξ y) := by
  suffices f : ∀ᶠ y in 𝓝 x, ∀ i : Fin (r.n+1), x < y → y < r.T →
      0 < Int.fract ((sheet r ξ y).last i) ∧ ∀ j,
      0 < Int.fract ((sheet r ξ y).left j i) by
    filter_upwards [f] with y v m g i h
    exact v ⟨i,h⟩ m g
  apply eventually_all.mpr
  intro i
  have t := strict_near (x:=x) (f:=fun y => (sheet r ξ y).last i)
    (by simp only [sheet,Data.last,Data.center,Problem.σ];fun_prop)
  have w : ∀ᶠ y in 𝓝 x, ∀ j : Fin 3, (sheet r ξ y).left j i ≠ (sheet r ξ x).left j i →
      0 < Int.fract ((sheet r ξ y).left j i) := by
    apply eventually_all.mpr
    intro j
    apply strict_near (f:=fun y => (sheet r ξ y).left j i)
    simp only [sheet,Data.left,Data.κ,Data.z,Data.third,Data.center,Problem.σ]
    split_ifs <;> fun_prop
  filter_upwards [t,w] with y h k m g
  obtain ⟨short,long⟩ := e.motion l m g
  have c := mul_left_injective₀ (e.center_ne i)
  constructor
  · apply h
    simp only [sheet,Data.last,Data.center]
    exact fun eq => short.ne (c (sub_right_inj.mp eq))
  intro j
  apply k
  simp only [sheet,Data.left,Data.κ,Data.z,Data.third,Data.center]
  have p : (y+r.σ y-1)*((i:ℝ)-r.n/2) ≠ (x+r.σ x-1)*((i:ℝ)-r.n/2) :=
    fun eq => (sub_lt_sub_right long 1).ne' (c eq)
  have q : (1-r.σ y)*((i:ℝ)-r.n/2) ≠ (1-r.σ x)*((i:ℝ)-r.n/2) :=
    fun eq => (sub_lt_sub_left short 1).ne' (c eq)
  split_ifs <;> intro b
  · exact p (by linarith only [b])
  · exact p (by linarith only [b])
  · exact q (by linarith only [b])

end Eligible
end

section
/-! A rational graph parameter in the prescribed short open interval. -/
open Filter Topology

namespace Eligible

variable {r : Problem} {u : ℝ}

/-- Select a rational slope in any allowed phase window and outside
any additional finite set of forbidden values. -/
theorem rational (e : Eligible r) (a : 0 ≤ u) (b : u < (r.n:ℝ)*r.σ r.base)
    (ξ : ℝ) (s : Finset ℝ) :
    ∃ t : ℚ, r.base < (t:ℝ) ∧ (t:ℝ) < r.T ∧ (t:ℝ) ∉ s ∧
      u < (r.n:ℝ)*r.σ t ∧ (r.n:ℝ)*r.σ t < u+0.02 ∧ Free (sheet r ξ t) := by
  let f := fun x : ℝ => (r.n:ℝ)*r.σ x
  have hf : Continuous f := by unfold f Problem.σ;fun_prop
  have top : f r.T = 0 := by
    have q := e.graph r.T
    have tp := e.positive.trans e.Tgt
    have z : r.σ r.T = 0 := by
      apply mul_right_cancel₀ tp.ne'
      linarith only [q]
    unfold f
    rw [z,mul_zero]
  obtain ⟨w,h,k⟩ := exists_between (lt_min (show u < f r.base from b)
    (show u < u+0.02 by linarith))
  obtain ⟨x,⟨l,d⟩,fx⟩ := intermediate_value_Ioo' e.Tgt.le hf.continuousOn
    (show w ∈ Set.Ioo (f r.T) (f r.base) from ⟨by rw [top];exact a.trans_lt h,(lt_min_iff.mp k).1⟩)
  have t := tendsto_order.mp (hf.tendsto x)
  have p : ∀ᶠ y in 𝓝 x, x < y → y ∉ s := by
    have q : ∀ᶠ y in 𝓝 x, ∀ i : ↥s, x < y → y ≠ (i:ℝ) := by
      apply eventually_all.mpr
      intro i
      rcases le_or_gt (i:ℝ) x with r|r
      · exact Eventually.of_forall fun _ v => (r.trans_lt v).ne'
      · filter_upwards [gt_mem_nhds r] with y j _
        exact (show y < (i:ℝ) from j).ne
    filter_upwards [q] with y m h g
    exact m ⟨y,g⟩ h rfl
  have z := (t.1 u (fx.symm ▸ h)).and ((t.2 (u+0.02)
    (by rw [fx];exact (lt_min_iff.mp k).2)).and (p.and (e.free l.le ξ)))
  obtain ⟨τ,lt,gt,low,high,ns,free'⟩ := rat_after z (sub_pos.mpr d)
  have r' : (τ:ℝ) < r.T := by linarith only [gt]
  exact ⟨τ,l.trans lt,r',ns lt,low,high,free' lt r'⟩

end Eligible
end

section
/-! Paper I, Lemma 7.2 including existence of its slope, with any additional finite list of ties to avoid. -/
def lift (r : Problem) (x : ℝ) (μ : ℤ) (t : ℚ) :=
  sheet r (x+(r.n:ℝ)*μ/2) t

namespace Eligible

variable {r : Problem} {x : ℝ}

/-- Pick the rational slope and lift together, with the freedom to exclude
any other finite set of slope ties. The lift does not depend on the field,
the three marked points, or the level being tested. -/
theorem choose (e : Eligible r) (v : x = 0 ∨ 1 < (r.n:ℝ)*r.σ r.base) (s : Finset ℝ) :
    ∃ (μ : ℤ) (t : ℚ), (μ=0 ∨ μ=1) ∧ r.base < (t:ℝ) ∧ (t:ℝ) < r.T ∧ (t:ℝ) ∉ s ∧
      0 < r.σ t ∧ (r.n:ℝ)*(r.σ r.base-r.σ t) < 1 ∧
      Free (lift r x μ t) ∧ 0.49 < (lift r x μ t).β ∧ (lift r x μ t).β < 1/2 := by
  obtain ⟨μ,u,m,a,b,c,f⟩ := phase e.odd e.pos v
  obtain ⟨t,l,d,ns,y,z,k⟩ := e.rational a b (x+(r.n:ℝ)*μ/2) s
  have p : 0 < r.σ t := pos_of_mul_pos_right (a.trans_lt y) (Nat.cast_nonneg _)
  refine ⟨μ,t,m,l,d,ns,p,by linarith only [y,c],k,?_⟩
  have w : (lift r x μ t).β = Int.fract (x+((r.n:ℝ)*μ-r.n*r.σ t)/2) := by
    simp only [lift,sheet,Data.β,Data.last,Data.center]
    congr 1
    ring
  rw [w]
  exact f _ y z

universe u

theorem lower_test (e : Eligible r) (v : x = 0 ∨ 1 < (r.n:ℝ)*r.σ r.base) (s : Finset ℝ) :
    ∃ (μ : ℤ) (t : ℚ), (μ=0 ∨ μ=1) ∧ r.base < (t:ℝ) ∧ (t:ℝ) < r.T ∧ (t:ℝ) ∉ s ∧
      let d := lift r x μ t
      Free d ∧ 0.49 < d.β ∧ d.β < 1/2 ∧ d.Valid ∧
      Dominates d.a d.R d.T ∧
      ∀ {K : Type u} [Field K] [CharZero K] {v : Fin 3 → K}, (∀ i, v i ≠ 0) →
        Function.Injective (d.jets v) := by
  obtain ⟨μ,t,m,l,h,out,u,p,free',b,c⟩ := e.choose v s
  obtain ⟨g,w⟩ := (e.box (x+(r.n:ℝ)*μ/2) t).valid l.le h.le u (e.graph _) p.le
  refine ⟨μ,t,m,l,h,out,free',b,c,g,g.dominates b c w,?_⟩
  intro K _ _ v a
  exact g.injective b c w a

end Eligible
end

end
end EPI.Moment.Rotation.LowerTest
