import EPIPaperICommonTwinLosses
import EPIPaperIEffectiveTenCenters
import EPIPaperICommonFiniteMarkTwoMillion

/-! Lemmas B.2 and B.3, including both lifts and all boundary cases. -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail Finset
open scoped Classical
variable {g : Strip} {y : Data} {j : Row} {x : Site} {P : Powers} {i : ℤ}

section
/-! Paper I, Lemma B.2, the ordinary choice with the actual degree and both integral powers. -/
/-- The chosen point determines both actual integer powers, and conversely their
residual canonical degree is the integer k at that same point. -/
structure PowerPoint (g : Strip) (y : Data) (x : Site) (P : Powers) : Prop where
  coordinates : x.M = g.M ∧ x.d = g.d ∧ x.t = g.t
  fast : 0 < P.a
  slow : 0 < P.b
  even : 2 ∣ P.a
  exact : Exact x y P
  positive : 0 < x.ell
  residual : x.k = (↑(y.k-11*P.a-P.b) : ℝ)
  height : x.s = g.start + 19*P.a + 3*x.k

theorem power_point (a : x.M = g.M ∧ x.d = g.d ∧ x.t = g.t)
    (h : Exact x y P) (e : 2 ∣ P.a) (l : 0 < x.ell)
    (u : 3700 < x.a) (v : 9000 < x.b) : PowerPoint g y x P := by
  rw [h.fast] at u
  rw [h.slow] at v
  refine ⟨a,?_,?_,e,h,l,?_,?_⟩
  · exact_mod_cast (by linarith only [u] : (0:ℝ) < P.a)
  · exact_mod_cast (by linarith only [v] : (0:ℝ) < P.b)
  · push_cast
    rw [← h.fast,← h.slow,← h.kd]
    exact x.identities.1.symm
  · rw [← h.fast,Strip.start,← a.1,← a.2.1,← a.2.2,Site.a]
    ring

/-- The ordinary choice in the two rows of the table, with the exact ratio
computed from the Euler cost of the chosen integer powers. -/
theorem power_choice (b : Band j g) (d : g.Represents y) :
    ∃ x P, PowerPoint g y x P ∧
      (-28 ≤ x.s ∧ x.s ≤ 37+j.B*g.M) ∧ (0 ≤ x.k ∧ x.k ≤ 37) ∧
      (j = .all → x.s < 0 → x.k < 30) ∧
      Crossed j x (y.deficit P / x.ell) := by
  obtain ⟨i,h,k,t⟩ := Strip.crossing b
  have l : 0 < (g.site i).ell := by linarith only [h.large.2.1]
  refine ⟨g.site i, Strip.powers y i, power_point ⟨rfl,rfl,rfl⟩
    (d.exact i) (Strip.even y i) l h.large.2.2.1 h.large.2.2.2,h.lattice,h.residue,?_,?_⟩
  · intro a p
    rcases k with u|u|u
    · simp [a] at u
    · linarith only [u]
    · exact (p.not_ge u).elim
  rw [d.deficit h,mul_div_cancel_right₀ _ l.ne']
  exact t
end

section
/-! Paper I, Lemma B.2 at large scales. The two lifts give separated slow powers. -/
namespace Twin
variable {r : Bool}

/-- The switch is strict at s=16. In particular k=38 belongs to the upper
representative, which occurs only for s<16. -/
theorem switch_bounds (g : Strip) (i : ℤ) :
    ((site true g i).k < 0 → 16 ≤ (site true g i).s) ∧
    (37 < (site true g i).k → (site true g i).s < 16) := by
  have b := rep_bounds i
  change ((lift true g i:ℝ) < 0 → 16 ≤ (g.site i).s) ∧
    (37 < (lift true g i:ℝ) → (g.site i).s < 16)
  have t : 0 ≤ (rep i:ℝ) ∧ (rep i:ℝ) ≤ 37 := by exact_mod_cast b
  by_cases h : (g.site i).s < 16
  · simp only [lift,ite_true,ite_eq_left h,Int.cast_add,Int.cast_ofNat]
    exact ⟨fun v => by linarith only [v,t.1],fun _ => h⟩
  · simp only [lift,ite_true,ite_eq_right h,Int.cast_sub,Int.cast_ofNat]
    exact ⟨fun _ => le_of_not_gt h,fun v => by linarith only [v,t.2]⟩

theorem Range.to_point (b : Range g) (d : g.Represents y) (h : Hit r g i) :
    PowerPoint g y (site r g i) (orders r g y i) ∧
      (-28 ≤ (site r g i).s ∧ (site r g i).s ≤ 37+0.000102*g.M) ∧
      (4.46 < y.deficit (orders r g y i) / (site r g i).ell ∧
       y.deficit (orders r g y i) / (site r g i).ell ≤ 5.63) := by
  have a := b.box h.inside r
  refine ⟨power_point ⟨rfl,rfl,rfl⟩ (integral d r i) (even r g y i)
    a.pos a.room.2.1 a.room.2.2.1,a.lattice,?_⟩
  rw [b.deficit d h,mul_div_cancel_right₀ _ a.pos.ne']
  exact ⟨h.floor,h.top⟩

def largeChoice (g : Strip) (y : Data) (x : Site) (P : Powers) : Prop :=
  PowerPoint g y x P ∧ (-28 ≤ x.s ∧ x.s ≤ 37+0.000102*g.M) ∧
  4.46 < y.deficit P / x.ell ∧ y.deficit P / x.ell ≤ 5.63

theorem separated_choices (b : Band .large g) (d : g.Represents y)
    (m : 2000000 ≤ g.M) :
    ∃ x P x' P', largeChoice g y x P ∧ largeChoice g y x' P' ∧
      (0 ≤ x.k ∧ x.k ≤ 37) ∧ (-38 ≤ x'.k ∧ x'.k ≤ 75) ∧
      (x'.k < 0 → 16 ≤ x'.s) ∧ (37 < x'.k → x'.s < 16) ∧
      2 ≤ |P'.b-P.b| := by
  have t : Range g := ⟨b,m⟩
  obtain ⟨i,h⟩ := t.hit false
  obtain ⟨l,u⟩ := t.hit true
  refine ⟨_,_,_,_,t.to_point d h,t.to_point d u,?_,(t.box u.inside true).residue,
    (switch_bounds g l).1,(switch_bounds g l).2,?_⟩
  · change 0 ≤ (rep i:ℝ) ∧ (rep i:ℝ) ≤ 37
    exact_mod_cast rep_bounds i
  · rcases t.separate h u y with z|z
    · exact le_trans (by omega) (le_abs_self _)
    · exact le_trans (by omega) (neg_le_abs _)

end Twin
end

section
/-! Paper I, Lemma B.3 with the new interval, length and discrepancy. -/
/-- Lemma B.3 with the paper's indexing of fractional parts, including all
boundary values of b and z. -/
theorem lemma_B_3_094 {b : ℕ} (n : 9000 ≤ b) {z : ℝ} (lo : 0.404 ≤ z) (hi : z ≤ 0.4151) :
    |(∑ i ∈ range b, Int.fract (((i:ℝ)+1)*z))/(b:ℝ) - 1/2| ≤ 0.0325 := by
  have b₀ : (0:ℝ) < b := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 9000) n)
  have e : ∀ i : ℕ, ((i:ℝ)+1)*z = z+i*z := fun _ => by ring
  simp_rw [e]
  have y := ten_centers n lo hi
  rw [discrepancy,drift,sub_div,show (b:ℝ)/2/b=1/2 by rw [div_right_comm,div_self b₀.ne']] at y
  exact y
end

section
/-! Paper I, Lemma B.2 on the smaller cap also admits the second choice at large scale. -/
theorem Band.large_at_scale (b : Band j g) (h : 2000000 ≤ g.M) : Band .large g := by
  cases j with
  | large => exact b
  | all =>
    obtain ⟨_,⟨p,d⟩,⟨l,u⟩,⟨c,e⟩⟩ := b
    refine ⟨?_,⟨p,?_⟩,⟨?_,?_⟩,c,?_⟩
    · norm_num [Row.mean]; linarith only [h]
    · norm_num [Row.v] at d ⊢
      linarith only [h,d]
    · norm_num [Row.α] at l ⊢
      linarith only [h,l]
    · norm_num [Row.β] at u ⊢
      linarith only [h,u]
    · norm_num [Row.v] at e ⊢
      linarith only [sq_nonneg g.M,e]

/-- Lemma B.2 in the chosen coordinates. At the larger scales the *same*
distinguished mark and plane degree yield the two separated choices. -/
def PowerChoices (j : Row) (g : Strip) (y : Data) : Prop :=
  (∃ x P, PowerPoint g y x P ∧
      (-28 ≤ x.s ∧ x.s ≤ 37+j.B*g.M) ∧ (0 ≤ x.k ∧ x.k ≤ 37) ∧
      (j = .all → x.s < 0 → x.k < 30) ∧ Crossed j x (y.deficit P / x.ell)) ∧
  (2000000 ≤ g.M →
    ∃ x P x' P', Twin.largeChoice g y x P ∧ Twin.largeChoice g y x' P' ∧
      (0 ≤ x.k ∧ x.k ≤ 37) ∧ (-38 ≤ x'.k ∧ x'.k ≤ 75) ∧
      (x'.k < 0 → 16 ≤ x'.s) ∧ (37 < x'.k → x'.s < 16) ∧ 2 ≤ |P'.b-P.b|)

theorem power_choices (b : Band j g) (d : g.Represents y) : PowerChoices j g y :=
  ⟨power_choice b d, fun h => Twin.separated_choices (b.large_at_scale h) d h⟩
end

section
/-! The choice of powers on the actual nonconstant lists from Theorem B.1. -/
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Incidence.Coble.SmoothingWithArcs EPI.Directional BiranII
open EPI.Elliptic.FiniteMark

/-- A single ordering works for every integral plane degree in the closed strip.
It also serves for the two choices whenever the original mean is at least two million. -/
theorem lemma_B_2_094 {q : TenOrders} (h : InCap j q) (a : ∃ i k, q i ≠ q k) :
    ∃ σ : Equiv.Perm (Fin 10), Oriented (signed q ∘ σ) ∧
      ∀ d : ℕ, radius (realOrders q) ≤ d → (d:ℝ) ≤ radius (realOrders q)+EPI.Tail.r-3 →
        let D := planeData (q ∘ σ) d
        (capStrip D).M = average q ∧ PowerChoices j (capStrip D) (numbers D) := by
  obtain ⟨σ,p,_,r⟩ := angular_order h a
  refine ⟨σ,p,fun d l u => ⟨?_,power_choices (r d l u) (represents _)⟩⟩
  exact (Ten.perm (signed q) σ).1.trans (actual_scale q).2.1
end

end
end EPI.Mixed.Effective
