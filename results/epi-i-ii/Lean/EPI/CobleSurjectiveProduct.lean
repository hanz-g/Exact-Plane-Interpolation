import EPI.CobleHighFree

/-! Equality of high restriction dimensions upgrades multiplication by a section to an isomorphism modulo the prime equation. The lifted identity respects all degree and ideal bounds. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

open EPI.Leading Module

open EPI.Incidence.Coble.Torsion
variable {d : ℕ}

theorem Actual.generate_mod {c : Div} (u : Actual v a f) (p : Prime f)
    (l : g ∈ sections v b) (e : ¬f ∣ g) (h : 0 ≤ b.1) (k : 0 ≤ c.1)
    (s : finrank K (W v f (b+c)) ≤ finrank K (W v f c))
    {r : R K} (m : r ∈ sections v (b+c)) :
    ∃ t ∈ sections v (b+c-a), ∃ y ∈ sections v c, r = f*t + g*y := by
  let := in_domain p
  have x : res f g ∈ W v f b := mem_W.mpr ⟨_,l,rfl⟩
  have q : Shift (fun _ => W v f c) (fun _ => W v f (b+c)) (res f g) 0 :=
    Shift.from_dimension (mt res_zero.mp e) (fun _ i => restriction_mul h k x i) s
  obtain ⟨w,i,z⟩ := q.back (res f r) (mem_W.mpr ⟨_,m,rfl⟩)
  obtain ⟨y,j,rfl⟩ := mem_W.mp i
  obtain ⟨t,o⟩ := res_zero.mp (show res f (r-g*y) = 0 by
    rw [map_sub,map_mul,z,sub_self])
  have v' := (sections v (b+c)).sub_mem m (sections_mul h k l j)
  rw [o] at v'
  exact ⟨t,u.divide (add_nonneg h k) v',y,j,sub_eq_iff_eq_add.mp o⟩

theorem Actual.eventual_surjective (u : Actual v a f) (i : Function.Injective v)
    (t : Nonnegative b) (q : pair b a = 0) :
    ∃ c : ℕ, ∀ d : ℕ, c ≤ d →
    finrank K (W v f (b+twist a d)) = finrank K (W v f (twist a d)) := by
  have m (j : Ten) : a.2 j ≤ (b+a).2 j := le_add_of_nonneg_left (t.2 j)
  obtain ⟨l,_,s⟩ := u.curve_high i (m:=a.2) (fun _ => le_rfl)
  obtain ⟨k,_,h⟩ := u.curve_high i m
  refine ⟨l.toNat+k.toNat,fun d w => ?_⟩
  have r := u.nonnegative.1
  have y := t.1
  have n := s (twist a d) rfl (by change l ≤ a.1+d;omega)
  have x := h (b+twist a d) rfl (by change k ≤ b.1+(a.1+d);omega)
  rw [pair_add,q,zero_add] at x
  omega

end
end EPI.Incidence.Coble
