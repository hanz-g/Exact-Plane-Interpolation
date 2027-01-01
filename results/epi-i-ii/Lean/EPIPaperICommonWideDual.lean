import EPIPaperICommonWideWidth
import EPI.RotationModel

/-! The complete numerical statement of I Lemma 8.1, its upper extension and the original jet cost -/

namespace EPI.Moment.Rotation.Wide
noncomputable section
set_option autoImplicit false
open Finset
open ShortGrid
universe u
open Filter Topology

open EPI.Moment.Line
open EPI.Moment.Rotation.Profile (prefix_iff prefix_card)
open Problem
variable {r : Problem} {t H : ℝ}


section
/-! Identify the four pole arrays at the graph point, with the signs of both characters -/
def Poles (r : Problem) (ξ : ℝ) (P : Fin 3 → ℕ → ℤ) (R : ℕ → ℤ) (l s : ℝ) :=
  0 < l ∧ l < 1 ∧ 0 < s ∧ s < 1 ∧ ∀ i, i < r.a →
    Strict (r.κ+l*r.c i) (P 0 i) ∧ Strict (-r.κ+l*r.c i) (P 1 i) ∧
    Strict (pole3 r ξ s i) (P 2 i) ∧ Strict (pole4 r ξ s i) (R i)

theorem Poles.plain {μ : ℤ} {P : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ} {l s : ℝ}
    (g : Poles r (phase r 0 μ) P R l s) : r.Characters μ P R l s := by
  refine ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,fun i a => ?_⟩
  obtain ⟨x,y,u,v⟩ := g.2.2.2.2 i a
  refine ⟨x,y,?_,?_⟩
  · rw [show (9-(μ:ℝ))*r.n/2+(1-s)*r.c i = pole3 r (phase r 0 μ) s i by
      unfold pole3 phase; ring]
    exact u
  simpa only [pole4,phase,zero_add] using v

namespace Shift

variable {ξ : ℝ}

theorem long_value (w : Shift r H t) (ξ : ℝ) (i : ℕ) :
    (w.series ξ).z i/2 = r.lift t*r.c i := by
  change ((t+r.σ t-1)*r.c i)/2 = ((t+r.σ t-1)/2)*r.c i
  ring

theorem strict (w : Shift r H t) (x : r.Long (r.lift t)) (y : short r ξ (r.σ t)) :
    (w.series ξ).Nonintegral := by
  intro i p
  obtain ⟨a,b⟩ := x.2.2 i p
  obtain ⟨c,d⟩ := y.2.2 i p
  refine ⟨strict_fract d,fun j => ?_⟩
  fin_cases j
  · change 0 < Int.fract (r.κ+(w.series ξ).z i/2)
    rw [w.long_value]
    exact strict_fract a
  · change 0 < Int.fract (-r.κ+(w.series ξ).z i/2)
    rw [w.long_value]
    exact strict_fract b
  exact strict_fract c

theorem poles (w : Shift r H t) (x : r.Long (r.lift t)) (y : short r ξ (r.σ t))
    {l s : ℝ} (u : r.Long l) (v : short r ξ s) :
    Poles r ξ (w.series ξ).P (w.series ξ).R l s := by
  refine ⟨u.1,u.2.1,v.1,v.2.1,fun i p => ?_⟩
  obtain ⟨a,b⟩ := x.2.2 i p
  obtain ⟨c,d⟩ := y.2.2 i p
  change Strict _ ⌊r.κ+(w.series ξ).z i/2⌋ ∧ Strict _ ⌊-r.κ+(w.series ξ).z i/2⌋ ∧
    Strict _ ⌊pole3 r ξ (r.σ t) i⌋ ∧ Strict _ ⌊pole4 r ξ (r.σ t) i⌋
  rw [w.long_value,a.floor,b.floor,c.floor,d.floor]
  exact ⟨(u.2.2 i p).1,(u.2.2 i p).2,v.2.2 i p⟩

end Shift
end

section
/-! Use even power only for the exact half-turn and strict movement of the columns -/
theorem half_turn (u : Frame) (h : u.Common) (x : ℝ) :
    u.Fewer (Int.fract x) ∨ u.Fewer (Int.fract (x+1/2)) := by
  have b := Int.fract_lt_one x
  have l := Int.fract_nonneg x
  have v : Int.fract (x+1/2) = Int.fract (Int.fract x+1/2) := by
    conv => rhs; arg 1; lhs; unfold Int.fract
    rw [sub_add_eq_add_sub,Int.fract_sub_intCast]
  rw [v]
  rcases lt_or_ge (Int.fract x) (1/2) with y|y
  · rw [(Int.fract_eq_self.mpr ⟨by linarith only [l],by linarith only [y]⟩ :
      Int.fract (Int.fract x+1/2) = Int.fract x+1/2)]
    exact Frame.lower h l y.le
  have p : Int.fract (Int.fract x+1/2) = Int.fract x-1/2 := by
    rw [show Int.fract x+1/2 = Int.fract x-1/2+((1:ℤ):ℝ) by norm_num; ring,
      Int.fract_add_intCast,Int.fract_eq_self]
    exact ⟨sub_nonneg.mpr y,by linarith only [b]⟩
  rw [p,or_comm]
  have q := Frame.lower h (sub_nonneg.mpr y) (by linarith only [b])
  rwa [sub_add_cancel] at q

theorem Window.odd (w : Window r H) :
    ∃ j : ℤ, (r.n:ℝ)/2 = 1/2 + (j:ℝ) := by
  have := w.size
  have := w.even
  have g : (r.n:ℤ) = 1+2*((r.a:ℤ)/2-1) := by unfold n; omega
  have b := congrArg (fun x : ℤ => (x:ℝ)) g
  push_cast at b
  exact ⟨(r.a:ℤ)/2-1,by push_cast; linarith only [b]⟩

theorem Shift.select (w : Shift r 0.84 t) (θ : ℝ) :
    ∃ μ, Lift μ ∧ w.frame.Fewer (w.series (phase r θ μ)).β := by
  let x := θ-r.σ t*r.c r.n
  have a : (w.series (phase r θ 0)).β = Int.fract x := by
    change Int.fract (phase r θ 0-r.σ t*r.c r.n) = _
    simp [phase,x]
  have b : (w.series (phase r θ 1)).β = Int.fract (x+1/2) := by
    obtain ⟨j,u⟩ := w.start.odd
    change Int.fract (phase r θ 1-r.σ t*r.c r.n) = _
    rw [phase,Int.cast_one,one_mul,u,show θ+(1/2+(j:ℝ))-r.σ t*r.c r.n = x+1/2+j by
      unfold x; ring,Int.fract_add_intCast]
  rcases half_turn w.frame w.common x with v|v
  · exact ⟨0,Or.inl rfl,by rwa [a]⟩
  exact ⟨1,Or.inr rfl,by rwa [b]⟩
end

section
/-! A common rational placement realizes the open rectangle for either short character -/
structure Placement (w : Window r H) (θ : ℝ) where
  t : ℚ
  graph : Shift r H t
  close : (t:ℝ)-r.base < w.width θ

theorem Window.place (w : Window r H) (θ : ℝ) : Nonempty (Placement w θ) := by
  obtain ⟨t,a,b⟩ := w.shift (w.width_pos θ)
  exact ⟨t,a,b⟩

namespace Placement

variable {w : Window r H} {θ : ℝ} {μ : ℤ}

def series (p : Placement w θ) (μ : ℤ) := p.graph.series (phase r θ μ)

theorem inside (p : Placement w θ) : r.Long (r.lift p.t) ∧
    ∀ μ, Lift μ → short r (phase r θ μ) (r.σ p.t) :=
  w.inside θ (sub_pos.mp p.graph.motion.2.2.1) (p.graph.motion.2.2.2.trans p.close)
    (sub_pos.mp p.graph.motion.1) (p.graph.motion.2.1.trans p.close)

theorem coherent (p : Placement w θ) (h : Lift μ) : (p.series μ).Coherent :=
  p.graph.coherent _ (p.graph.strict p.inside.1 (p.inside.2 _ h))

theorem poles (p : Placement w θ) (h : Lift μ) {l s : ℝ}
    (a : 0 < l-r.lam) (b : l-r.lam < w.width θ)
    (u : 0 < r.σ r.base-s) (v : r.σ r.base-s < w.width θ) :
    Poles r (phase r θ μ) (p.series μ).P (p.series μ).R l s := by
  obtain ⟨x,y⟩ := w.inside θ (sub_pos.mp a) b (sub_pos.mp u) v
  exact p.graph.poles p.inside.1 (p.inside.2 _ h) x (y _ h)

theorem stable (p : Placement w 0) (h : Lift μ) :
    r.Stable μ (p.series μ).P (p.series μ).R := by
  refine ⟨w.width 0,w.width_pos 0,fun l s a b u v => Poles.plain ?_⟩
  exact p.poles h (sub_pos.mpr a) (by linarith only [b]) (sub_pos.mpr v)
    (by linarith only [u])

theorem length (p : Placement w θ) (μ : ℤ) :
    (p.series μ).q = lengths r.b r.z := by
  funext i
  unfold series Series.q
  rw [p.graph.series_T]
  rfl

end Placement
end

section
/-! The decreasing short column already is its own descending rearrangement -/
theorem decreasing_order {a : ℕ} {R : ℕ → ℤ} (h : Decreasing a R) (i : Fin a) :
    ordered a R i = R i := by
  refine le_antisymm ?_ ((ordered_iff _).mpr ?_)
  · by_contra! g
    have w := (ordered_iff (T:=R) i).mp (le_refl (ordered a R i))
    have t : (Ico 0 a).filter (fun j => ordered a R i ≤ R j) ⊆ range i.val := by
      intro j b
      obtain ⟨c,d⟩ := mem_filter.mp b
      apply mem_range.mpr
      by_contra! q
      exact g.not_ge (d.trans (h q (mem_Ico.mp c).2))
    exact w.not_ge (by simpa only [above,card_range,Nat.succ_eq_add_one] using card_le_card t)
  have t : range (i.val+1) ⊆ (Ico 0 a).filter (fun j => R i ≤ R j) := by
    intro j b
    have v := Nat.le_of_lt_succ (mem_range.mp b)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,v.trans_lt i.isLt⟩,h v i.isLt⟩
  exact Nat.succ_le_iff.mp (by simpa only [above,card_range,Nat.succ_eq_add_one] using card_le_card t)

namespace Series

theorem Simultaneous.bounds {f : Series} (h : f.Simultaneous) (i : Fin f.a) :
    f.R i ≤ ordered f.a f.capacityLevel i ∧ ordered f.a f.capacityLevel i ≤ f.R i+1 := by
  rw [← decreasing_order f.decreasing]
  exact h.2 i

theorem Coherent.top {f : Series} (h : f.Coherent) (e : f.u.Ends f.a) (i : Fin f.a) :
    ordered f.a f.capacityLevel i ≤ f.R i+1 := by
  have a := dominance_iff_sorted.mp (h.sufficient e) i
  have b : ∀ j, j < f.a →
      Line.level f.a (f.e+1) (total f.P) f.q j = f.capacityLevel j-1 :=
    fun _ _ => shift_level _ _ _ _ _
  rw [ordered_shift b,decreasing_order f.decreasing,sub_le_iff_le_add] at a
  exact a

end Series
end

section
/-! I Lemma 8.1 on the entire numerical window, pointwise and with independent slope choices -/
namespace Placement

variable {w : Window r H} {θ : ℝ} {μ : ℤ}

theorem upper (p : Placement w θ) (h : Lift μ) (i : Fin r.a) :
    ordered r.a (p.series μ).capacityLevel i ≤ (p.series μ).R i+1 :=
  (p.coherent h).top p.graph.ends i

theorem surjective (p : Placement w θ) (h : Lift μ) {K : Type u} [Field K] [CharZero K]
    {x : Fin 3 → K} (v : ∀ j, x j ≠ 0) :
    Function.Surjective ((p.series μ).jets x (r.e+1)) :=
  (p.coherent h).surjective p.graph.ends v

theorem simultaneous {w : Window r 0.84} (p : Placement w θ) :
    ∃ μ, Lift μ ∧ (p.series μ).Simultaneous := by
  obtain ⟨μ,h,b⟩ := p.graph.select θ
  exact ⟨μ,h,p.coherent h,(p.coherent h).interlaced p.graph.ends b⟩

end Placement

def FixedBox (w : Window r H) (θ : ℝ) (μ : ℤ) (f : Series) :=
  ∀ l s : ℝ, 0 < l-r.lam → l-r.lam < w.width θ →
    0 < r.σ r.base-s → r.σ r.base-s < w.width θ →
    Poles r (phase r θ μ) f.P f.R l s

/-- The upper inequality remains valid at the enlarged endpoint, for either lift.
All coefficients and all nonzero branch parameters can be chosen afterwards. -/
theorem Window.either (w : Window r 0.90) (θ : ℝ) :
    ∃ p : Placement w θ, 0 < w.width θ ∧ ∀ μ, Lift μ →
    FixedBox w θ μ (p.series μ) ∧
    (∀ i : Fin r.a, ordered r.a (p.series μ).capacityLevel i ≤ (p.series μ).R i+1) ∧
    ∀ (K : Type u) [Field K] [CharZero K] (x : Fin 3 → K), (∀ j, x j ≠ 0) →
      Function.Surjective ((p.series μ).jets x (r.e+1)) := by
  obtain ⟨p⟩ := w.place θ
  exact ⟨p,w.width_pos θ,fun _ h =>
    ⟨fun _ _ => p.poles h,p.upper h,fun _ _ _ _ v => p.surjective h v⟩⟩

/-- The same lift works at every signed level, over the whole independent rectangle. -/
theorem Window.dual (w : Window r 0.84) (θ : ℝ) :
    ∃ (p : Placement w θ) (μ : ℤ), Lift μ ∧ 0 < w.width θ ∧
      FixedBox w θ μ (p.series μ) ∧
      (∀ i : Fin r.a, (p.series μ).R i ≤ ordered r.a (p.series μ).capacityLevel i ∧
        ordered r.a (p.series μ).capacityLevel i ≤ (p.series μ).R i+1) ∧
      ∀ (K : Type u) [Field K] [CharZero K] (x : Fin 3 → K), (∀ j, x j ≠ 0) →
        Function.Injective ((p.series μ).jets x r.e) ∧
        Function.Surjective ((p.series μ).jets x (r.e+1)) ∧
        (Module.finrank K (LinearMap.ker ((p.series μ).jets x (r.e+1))):ℤ) =
          (r.a:ℤ)+(p.series μ).index := by
  obtain ⟨p⟩ := w.place θ
  obtain ⟨μ,h,v⟩ := p.simultaneous
  refine ⟨p,μ,h,w.width_pos θ,fun _ _ => p.poles h,v.bounds,?_⟩
  intro K _ _ x a
  exact ⟨(v.tests a).1,(v.tests a).2,v.kernel a⟩
end

section
/-! Jet lengths and their exact sum at the same reduced rational speed -/
open EPI.Tail EPI.Tail.Middle

variable {p q : ℕ}

theorem Series.quota_sum {r : Series} (h : admissible r.a r.b p q)
    (t : r.T = 1/(speed p q:ℝ)) :
    ∑ i ∈ range r.a, (r.q i:ℤ) = floorSum r.b (speed p q) := by
  have v : 0 < q := by have := h.2.2.2.1; omega
  rw [sum_exact v,evaluate_eq v,← One.lattice h,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Series.q,t,cast_speed,one_div_div,div_mul_eq_mul_div,
    show (q:ℝ)*(i+1) = ((q*(i+1):ℕ):ℝ) by push_cast; rfl,
    Int.floor_div_natCast,Int.floor_natCast,← Int.natCast_div,Int.toNat_sub]

theorem Placement.quota {w : Window r H} {θ : ℝ} (c : Placement w θ) (μ : ℤ)
    (h : admissible r.a r.b r.z.num.natAbs r.z.den) :
    ∑ i ∈ range r.a, ((c.series μ).q i:ℤ) = floorSum r.b r.z := by
  have g : (c.series μ).T = 1/(speed r.z.num.natAbs r.z.den:ℝ) := by
    rw [reduced_speed w.speed_pos,Placement.series,c.graph.series_T]
    rfl
  have b := Series.quota_sum (r:=c.series μ) h g
  rw [reduced_speed w.speed_pos] at b
  exact b

theorem Placement.index {w : Window r H} {θ : ℝ} (c : Placement w θ) {μ : ℤ}
    (m : Lift μ) (h : admissible r.a r.b r.z.num.natAbs r.z.den) :
    2*(c.series μ).index = (r.a:ℤ)*(2*r.e+9*r.a-11)-2*floorSum r.b r.z := by
  rw [(c.coherent m).index_double]
  change _-2*(∑ i ∈ range r.a, ((c.series μ).q i:ℤ)) = _
  rw [c.quota μ h]
  rfl
end

end
end EPI.Moment.Rotation.Wide
