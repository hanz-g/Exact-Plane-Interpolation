import EPIPaperICommonEffectiveCrossing

/-! A shifted interval estimate obtained by taking the predecessor of the first strict excess. -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail Finset

section
/-! The shifted rectangle for the two radii 0.000002 and 0.0003. -/
namespace Printed

variable {j : Row} {g : Strip} {l i : ℤ}

/-- These are the two rows of the printed table, including the smaller
horizontal bounds for the shifted rectangle. -/
def variance (j : Row) : ℝ := if j = .all then 0.0000000000400005 else 0.00000090001

def drift (j : Row) : ℝ := if j = .all then 0.00000000225 else 0.0000506

def low (j : Row) : ℝ := if j = .all then 3.61 else 4.10

def high (j : Row) : ℝ := if j = .all then 5.45 else 5.40

def minimum (j : Row) : ℝ := if j = .all then 149999 else 500000

def radius (j : Row) : ℝ := if j = .all then 0.000002 else 0.0003

structure Input (j : Row) (g : Strip) : Prop where
  scale : minimum j ≤ g.M
  eta : 0 ≤ g.d - Real.sqrt 10 * g.M ∧
    g.d - Real.sqrt 10 * g.M ≤ 0.163 + variance j * g.M / (2 * Real.sqrt 10)
  mark : |g.t| ≤ 1.00001 * radius j * g.M
  euler : -0.258*g.M ≤ g.A ∧ g.A ≤ 0.258*g.M + variance j*g.M^2/2

def inside (j : Row) (g : Strip) (i : ℤ) :=
  -28 ≤ (g.site i).s ∧ (g.site i).s ≤ 37 + drift j * g.M

theorem Input.band (h : Input j g) : Band j g := by
  have c := h.scale
  have a : 0 < g.M := by cases j <;> norm_num [minimum] at c <;> linarith
  have u : 3.16227766016 < Real.sqrt 10 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have v : Real.sqrt 10 < 3.16227766017 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have y : variance j ≤ j.v := by cases j <;> norm_num [variance,Row.v]
  have f : variance j * g.M / (2 * Real.sqrt 10) ≤ j.v * g.M / (2*3.16227766016) := by
    apply div_le_div₀ _ (mul_le_mul_of_nonneg_right y a.le) (by norm_num) (by linarith only [u])
    exact mul_nonneg (by cases j <;> norm_num [Row.v]) a.le
  refine ⟨?_,⟨?_,?_⟩,?_,h.euler.1,?_⟩
  · cases j <;> norm_num [minimum,Row.mean] at c ⊢ <;> linarith only [c]
  · linarith only [h.eta.1,mul_lt_mul_of_pos_right u a]
  · linarith only [h.eta.2,f,mul_lt_mul_of_pos_right v a]
  · obtain ⟨p,q⟩ := abs_le.mp h.mark
    cases j <;> norm_num [radius,Row.α,Row.β] at p q ⊢ <;> constructor <;> linarith only [p,q,a]
  linarith only [h.euler.2,mul_le_mul_of_nonneg_right y (sq_nonneg g.M)]

theorem widen (h : Input j g) (w : inside j g i) : g.InRange j i := by
  have a : drift j ≤ j.B := by cases j <;> norm_num [drift,Row.B]
  exact ⟨w.1,w.2.trans (by gcongr;exact (Strip.Mpos h.band).le)⟩

end Printed
end

section
/-! Each upward jump is strictly shorter than the original closed interval. -/
namespace Printed

variable {j : Row} {g : Strip} {l i : ℤ}

theorem q_upper (h : Input j g) (w : inside j g i) :
    g.q i < 30 + drift j * g.M := by
  have m := Strip.Mpos h.band
  have b := Strip.bounds h.band (widen h w)
  have p : 0.0089*g.M < (g.site i).ell := b.size.ell.1
  have t := (Strip.triangle b.residue.1 b.residue.2).2
  have a : 0 < drift j * g.M := mul_pos (by cases j <;> norm_num [drift]) m
  have v : variance j < 2 * 0.0089 * drift j := by cases j <;> norm_num [variance,drift]
  have e := mul_lt_mul_of_pos_right v (sq_pos_of_pos m)
  have c := mul_lt_mul_of_pos_left p a
  rw [Strip.q, div_lt_iff₀ (by linarith only [p,m] : 0 < (g.site i).ell)]
  linarith only [t,h.euler.2,p,m,b.large.2.1,e,c]

theorem jump_bound (h : Input j g) (v : inside j g l) (w : inside j g (l+1)) :
    g.f (l+1) - g.f l < high j - low j := by
  have a := widen h v
  have b := widen h w
  have p : 0.0089*g.M < (g.site (l+1)).ell := (Strip.bounds h.band b).size.ell.1
  have m := h.scale
  have s : (g.site (l+1)).s = (g.site l).s + 1 := by
    simp only [Strip.linear,Int.cast_add,Int.cast_one,add_assoc]
  have d := g.delta l (l+1)
  have r := (Strip.bounds h.band a).residue
  rcases rep_unit l with z|z
  · have t : (g.site (l+1)).k = (g.site l).k + 13 := by
      simpa only [Strip.modulus,Int.cast_add,Int.cast_ofNat] using
        congrArg (fun n : ℤ => (n : ℝ)) z
    apply Strip.jump_lt h.band a b s (c:=8) (by linarith only [s,t,d])
    rw [t]
    have u := q_upper h v
    unfold J
    cases j <;> norm_num [minimum,drift,high,low] at u m ⊢ <;> linarith only [u,m,p,r.1]
  have t : (g.site (l+1)).k = (g.site l).k - 25 := by
    simpa only [Strip.modulus,Int.cast_sub,Int.cast_ofNat] using
      congrArg (fun n : ℤ => (n : ℝ)) z
  apply Strip.jump_lt h.band a b s (c:=-16) (by linarith only [s,t,d])
  rw [t]
  have u := (Strip.q_bound h.band a).1
  unfold J
  cases j <;> norm_num [minimum,high,low] at m ⊢ <;> linarith only [u,m,p,r.2]
end Printed
end

section
/-! Use the first strict excess on the shifted lattice to locate the interval. -/
namespace Printed

variable {j : Row} {g : Strip} {l i : ℤ}

/-- Stop at the first strict excess of the *upper* endpoint. Its
predecessor works, without a real root or a monotonicity argument. -/
theorem predecessor (h : Input j g) :
    ∃ i : ℤ, inside j g i ∧ low j < g.f i ∧ g.f i ≤ high j := by
  let U := 37 + drift j * g.M
  let z := ⌊U - g.start⌋
  have b : 0 < drift j * g.M :=
    mul_pos (by cases j <;> norm_num [drift]) (Strip.Mpos h.band)
  have t : 36 + drift j * g.M < (g.site z).s := by
    rw [Strip.linear]
    have p : 37 + drift j*g.M - g.start < (z:ℝ) + 1 := Int.lt_floor_add_one _
    linarith only [p]
  have v : inside j g z := by
    refine ⟨by linarith only [t,b],?_⟩
    have p : (z:ℝ) ≤ 37 + drift j*g.M - g.start := Int.floor_le _
    rw [Strip.linear]
    linarith only [p]
  have lim : 5 ≤ high j ∧ high j ≤ 6 := by cases j <;> norm_num [high]
  let P (i : ℤ) := inside j g i ∧ high j < g.f i
  have e : ∃ i, P i := by
    refine ⟨z,v,?_⟩
    unfold Strip.f
    linarith only [q_upper h v,lim.2,t]
  have c : ∃ m, ∀ i, P i → m ≤ i := by
    refine ⟨⌈-28-g.start⌉,fun i p => Int.ceil_le.mpr ?_⟩
    have y := p.1.1
    rw [Strip.linear] at y
    linarith only [y]
  obtain ⟨i,⟨w,r⟩,q⟩ := Int.exists_least_of_bdd c e
  have a : inside j g (i-1) := by
    have s : (g.site (i-1)).s = (g.site i).s - 1 := by
      rw [Strip.linear,Strip.linear,Int.cast_sub,Int.cast_one,← add_sub_assoc]
    have u := r
    unfold Strip.f at u
    have k := (Strip.q_bound h.band (widen h w)).1
    exact ⟨by linarith only [s,u,k,lim.1],by linarith only [s,w.2]⟩
  have gap := jump_bound h a (by rwa [sub_add_cancel] : inside j g (i-1+1))
  rw [sub_add_cancel] at gap
  refine ⟨i-1,a,by linarith only [gap,r],le_of_not_gt fun u => ?_⟩
  have m := q (i-1) ⟨a,u⟩
  omega
end Printed

open Printed

theorem lemma_C_2 {g : Strip} {j : Row} {y : Data} (h : Input j g)
    (r : g.Represents y) :
    ∃ i : ℤ, inside j g i ∧ 0 ≤ (g.site i).k ∧ (g.site i).k ≤ 37 ∧
      2 ∣ (Strip.powers y i).a ∧ Exact (g.site i) y (Strip.powers y i) ∧
      low j < y.deficit (Strip.powers y i) / (g.site i).ell ∧
      y.deficit (Strip.powers y i) / (g.site i).ell ≤ high j := by
  obtain ⟨i,v,q⟩ := Printed.predecessor h
  have a := Strip.bounds h.band (widen h v)
  refine ⟨i,v,a.residue.1,a.residue.2,Strip.even y i,r.exact i,?_⟩
  rwa [r.deficit a,mul_div_cancel_right₀ _ (by linarith only [a.large.2.1] :
    (g.site i).ell ≠ 0)]
end

end
end EPI.Mixed.Effective
