import EPI.CobleEffective

/-! Choose the sign by intersection with the given root. Half their sum is integral, has even nonnegative square, and meets the original root in its own square. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

variable {K : Type*} [Field K] {v : Ten → K × K} {a b z : Div}

structure Comparison (v : Ten → K × K) (a b : Div) : Prop where
  root : Root b
  bound : -4 ≤ b.1 ∧ b.1 ≤ 4
  nonneg : 0 ≤ pair a b
  same : b.1 % 2 = a.1 % 2 ∧ ∀ i, b.2 i % 2 = a.2 i % 2
  excluded : ¬ Effective v b ∧ ¬ Effective v (-b)

theorem Root.compare (r : Root a) (e : FieldOfDefinition →+* K) :
    ∃ b, Comparison (site (point e)) a b := by
  obtain ⟨m,h,x⟩ := all_masks (signBit a)
  obtain ⟨l,d,p⟩ := r.pattern x
  have b := rep_root l
  have f := rep_excluded e h l
  have t := rep_bound m
  rcases le_total 0 (pair a (rep m)) with u|u
  · exact ⟨rep m,b,by omega,u,⟨d,p⟩,f⟩
  refine ⟨-(rep m),b.opposite,?_,?_,⟨?_,?_⟩,f.2,by rw [neg_neg];exact f.1⟩
  · change -4 ≤ -(rep m).1 ∧ -(rep m).1 ≤ 4
    omega
  · rw [neg_pair];omega
  · change -(rep m).1 % 2 = _
    omega
  intro i
  change -(rep m).2 i % 2 = _
  have := p i
  omega

def half (a b : Div) : Div := ((a.1+b.1)/2,fun i => (a.2 i+b.2 i)/2)

theorem Comparison.twice (h : Comparison v a b) : half a b + half a b = a + b := by
  ext i
  · have := h.same.1
    change (a.1+b.1)/2+(a.1+b.1)/2 = a.1+b.1
    omega
  have := h.same.2 i
  change (a.2 i+b.2 i)/2+(a.2 i+b.2 i)/2 = a.2 i+b.2 i
  omega

theorem even_square (h : Kdot z = 0) : 2 ∣ norm z := by
  have l : (2:ℤ) ∣ (∑ i, z.2 i ^ 2) - ∑ i, z.2 i := by
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro i _
    have := square_mod_four (z.2 i)
    omega
  have := square_mod_four z.1
  rw [k_formula] at h
  rw [norm_formula]
  omega

theorem Comparison.half_data (c : Comparison v a b) (r : Root a) :
    Kdot (half a b) = 0 ∧ norm (half a b) = pair (half a b) a ∧ 0 ≤ norm (half a b) := by
  have u := congrArg Kdot c.twice
  simp only [Kdot,pair_add] at u
  have k : Kdot (half a b) = 0 := by
    change Kdot (half a b)+Kdot (half a b) = Kdot a + Kdot b at u
    rw [r.orth,c.root.orth] at u
    omega
  have l := congrArg norm c.twice
  have t := congrArg (fun y => pair y a) c.twice
  rw [norm_add,norm_add,r.neg,c.root.neg,← norm] at l
  simp only [pair_add,commute b a,show pair a a = -2 from r.neg] at t
  have w := c.nonneg
  have p := even_square k
  exact ⟨k,by omega,by omega⟩

end
end EPI.Incidence.Coble
