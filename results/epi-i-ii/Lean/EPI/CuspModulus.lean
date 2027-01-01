import EPI.CuspEliminate

/-! A unit multiple of 13 squared as the exact determinant certificate. A common 13 is divided out only after reducing the last two rows to the recorded residues. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

theorem two : Modulus ((13:O)^2) second := by
  simpa only [map_pow,map_ofNat,map_natCast,Nat.cast_ofNat] using (reductions (p:=13) 2).quad

theorem same {a b : O} (h : second a = second b) : red a = red b := by
  rw [← sub_eq_zero,← map_sub,first]
  exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    ((two _).mp (by rw [map_sub,h,sub_self]))

theorem divide {a b : O} (h : second a = 13 * second b) :
    ∃ c : O, a = 13*c ∧ red c = red b := by
  obtain ⟨q,e⟩ := (two (a-13*b)).mp (by rw [map_sub,map_mul,map_ofNat,h,sub_self])
  refine ⟨b+13*q,?_,?_⟩
  · rw [sub_eq_iff_eq_add.mp e]
    ring
  have z : red 13 = 0 := (first _).mpr (dvd_refl _)
  rw [map_add,map_mul,z,zero_mul,add_zero]

def ExactTwo (a : O) := ∃ y : O, IsUnit y ∧ a = 13^2 * y

theorem ExactTwo.nonzero {a : O} (h : ExactTwo a) : a ≠ 0 := by
  obtain ⟨u,l,rfl⟩ := h
  intro e
  have t := congrArg realize e
  rw [map_mul,map_pow,map_ofNat,map_zero] at t
  exact mul_ne_zero (by norm_num) (l.map realize).ne_zero t

theorem ExactTwo.pivot {n : ℕ} {M : Matrix (Fin (n+1)) (Fin (n+1)) O}
    (h : ExactTwo (step M).det) (q : IsUnit (M 0 0)) : ExactTwo M.det := by
  obtain ⟨z,s,l⟩ := h
  obtain ⟨r,y⟩ := (q.pow n).exists_right_inv
  have t : IsUnit r := ⟨⟨r,_,(mul_comm _ _).trans y,y⟩,rfl⟩
  refine ⟨M 0 0*z*r,(q.mul s).mul t,(q.pow n).mul_right_inj.mp ?_⟩
  rw [step_det,l]
  linear_combination -(M 0 0 * 13^2 * z) * y

end
end EPI.Incidence.Coble.Cusp
