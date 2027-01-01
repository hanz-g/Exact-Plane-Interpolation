import EPI.MarkedMeetSeparate

/-! Elementary marked Bézout at intersection number one. A known ordinary common zero leaves no room for any other zero in any blowup chart. -/
namespace EPI.Incidence.Coble.MarkedMeet
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.FastSmooth
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module EPI.Leading
open EPI.Incidence.Coble.Torsion
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T]
variable {U V : Submodule K T} {g x r : T}
variable {a b c : Div} {v : Ten → K × K} {f j l m : R K} {z : Fin 2 → K}

theorem eventually_one (u : Actual v a f) (i : Function.Injective v)
    (t : Nonnegative b) (q : pair b a = 1) :
    ∃ c : ℕ, ∀ d : ℕ, c ≤ d →
    finrank K (W v f (b+twist a d)) = finrank K (W v f (twist a d)) + 1 := by
  have m (j : Ten) : a.2 j ≤ (b+a).2 j := le_add_of_nonneg_left (t.2 j)
  obtain ⟨l,_,s⟩ := u.curve_high i (m:=a.2) (fun _ => le_rfl)
  obtain ⟨k,_,h⟩ := u.curve_high i m
  refine ⟨l.toNat+k.toNat,fun d w => ?_⟩
  have r := u.nonnegative.1
  have y := t.1
  have n := s (twist a d) rfl (by change l ≤ a.1+d;omega)
  have x := h (b+twist a d) rfl (by change k ≤ b.1+(a.1+d);omega)
  rw [pair_add,q] at x
  omega

theorem one_point (u : Actual v a f) (i : Function.Injective v) (p : Prime f)
    (t : Nonnegative b) (l : j ∈ sections v b) (e : ¬ f ∣ j) (q : pair b a = 1)
    (r : ∀ k, z ≠ markCoordinate (v k)) (uf : eval z f = 0) (uj : eval z j = 0)
    (P : Spot v) (x : value P a f = 0) (y : value P b j = 0) :
    P = .ordinary z r := by
  by_contra bad
  obtain ⟨c,h⟩ := eventually_one u i t q
  let d := c + (∑ k, (b+a).2 k).toNat
  have w := h (d+1) ((Nat.le_add_right c _).trans (Nat.le_succ d))
  have g : Generated v (b+twist a (d+1)) := by
    rw [add_twist]
    exact high_free (t.add u.nonnegative) i ((Nat.le_add_left _ c).trans (Nat.le_succ d))
  obtain ⟨m,bm,vm⟩ := g.away (.ordinary z r)
  obtain ⟨k,bk,vk,nk⟩ := separate_high r i (t.add u.nonnegative)
    (show (∑ k, (b+a).2 k).toNat ≤ d from Nat.le_add_left _ _) P bad
  rw [← add_twist] at bk nk
  obtain ⟨r',br,s,bs,rfl⟩ := generate_through u p l e t.1
    (u.nonnegative.twisted (d+1)).1 w uf uj bm vm bk vk
  rw [twist_commute,add_sub_cancel_left] at br
  rw [value_add,twist_commute,value_mul P u.nonnegative (t.twisted _) u.mem br,
    twist_commute,value_mul P t (u.nonnegative.twisted _) l bs,x,y,zero_mul,zero_mul,zero_add] at nk
  exact nk rfl

end
end EPI.Incidence.Coble.MarkedMeet
