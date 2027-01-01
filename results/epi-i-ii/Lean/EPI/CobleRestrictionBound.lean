import EPI.CobleMultiplication

/-! Degree plus one bounds the dimension of restrictions even for signed orders. This replaces a line bundle bound on the normalization. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Module
variable {f j : R K} {z : Div} {n : ℕ}

theorem large_mark (u : Actual v a f) (p : Prime f) (inj : Function.Injective v)
    {m : Ten → ℤ} (w : ∀ i, a.2 i ≤ m i) (g : ℤ) :
    ∃ c : Div, c.2 = m ∧ g ≤ c.1 ∧ 0 < finrank K (W v f c) := by
  obtain ⟨s,hs,t⟩ := u.curve_high inj w
  let r := ∑ i, m i * a.2 i
  let d := s+|g|+|r|+|norm a|+|Kdot a|+1
  let c : Div := (d,m)
  have y : 0 < a.1 := by rw [← u.degree]; exact_mod_cast positive_degree u.nz p.not_isUnit
  have j := le_abs_self g
  have k := le_abs_self r
  have l := le_abs_self (norm a)
  have i := le_abs_self (Kdot a)
  have z := abs_nonneg g
  have z₁ := abs_nonneg r
  have z₂ := abs_nonneg (norm a)
  have z₃ := abs_nonneg (Kdot a)
  have x : s ≤ d := by unfold d;omega
  have q : 0 < 2*d - 2*r - norm a - Kdot a := by unfold d;omega
  have n : d ≤ d*a.1 := by nlinarith
  have e := t c rfl x
  have a' : pair c a = d*a.1-r := rfl
  rw [a'] at e
  exact ⟨c,rfl,by change g ≤ d;unfold d;omega,by omega⟩

theorem Actual.restriction_bound [IsAlgClosed K] (u : Actual v a f) (inj : Function.Injective v)
    (p : Prime f) (d : 0 ≤ b.1) (t : 0 < finrank K (W v f b)) :
    (finrank K (W v f b) : ℤ) ≤ pair b a + 1 := by
  let := in_domain p
  let m (i : Ten) := a.2 i + |b.2 i|
  have x (i : Ten) : a.2 i ≤ m i := le_add_of_nonneg_right (abs_nonneg _)
  have y (i : Ten) : a.2 i ≤ (m+b.2) i := by
    rw [Pi.add_apply]
    unfold m
    have := neg_le_abs (b.2 i)
    omega
  obtain ⟨r,hr,s⟩ := u.curve_high inj x
  obtain ⟨k,hk,g⟩ := u.curve_high inj y
  obtain ⟨c,w,l,z⟩ := large_mark u p inj x (r+k)
  have h := s c w (by omega)
  have q := g (c+b) (by rw [Prod.snd_add,w]) (by rw [Prod.fst_add];omega)
  rw [pair_add] at q
  have o : Separates K (Coord f) := by
    intro v' t'
    obtain ⟨P,j,n⟩ := closed p t'
    exact ⟨onPoint P j,n⟩
  have := o.product z t (Y:=W v f (c+b))
    (fun _ h₁ _ h₂ => restriction_mul (by omega) d h₁ h₂)
  omega

end
end EPI.Incidence.Coble
