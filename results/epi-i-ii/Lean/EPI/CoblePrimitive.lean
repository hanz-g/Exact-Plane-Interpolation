import EPI.CobleRay

/-! Every nonzero future null lattice point has a primitive generator. A smallest positive additive coordinate provides the Bezout functional. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
variable {a b : Div}

def degMap : Div →+ ℤ where
  toFun a := a.1
  map_zero' := rfl
  map_add' _ _ := rfl

def entryMap (i : Ten) : Div →+ ℤ where
  toFun a := a.2 i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem divisor_coordinate (h : 0 < a.1) :
    ∃ n : ℤ, 0 < n ∧ (∃ c : Div →+ ℤ, c a = n) ∧ ∀ b : Div →+ ℤ, n ∣ b a := by
  classical
  let P (n : ℕ) := 0 < n ∧ ∃ c : Div →+ ℤ, c a = n
  have t : ∃ n, P n := ⟨a.1.toNat,by omega,degMap,(Int.toNat_of_nonneg h.le).symm⟩
  let n : ℤ := Nat.find t
  obtain ⟨p,c,y⟩ := Nat.find_spec t
  have z : 0 < n := by unfold n; omega
  refine ⟨n,z,⟨c,y⟩,fun b => ?_⟩
  have l := Int.emod_nonneg (b a) z.ne'
  have u := Int.emod_lt_of_pos (b a) z
  rw [Int.dvd_iff_emod_eq_zero]
  by_contra k
  have e : P (b a % n).toNat := by
    refine ⟨by omega,b - (b a / n) • c,?_⟩
    rw [Int.toNat_of_nonneg l,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply]
    change b a - b a / n * c a = _
    rw [show c a = n from y,Int.emod_def,mul_comm]
  have := Nat.find_min' t e
  unfold n at *
  omega

theorem norm_scale (q : ℤ) (a : Div) : norm (q • a) = q^2*norm a := by
  rw [norm,pair_scale,scale_pair,norm]
  ring

theorem Null.generator (u : Null a) : ∃ b, Primitive b ∧ ∃ n : ℤ, 0 < n ∧ a = n • b := by
  obtain ⟨n,z,⟨c,y⟩,k⟩ := divisor_coordinate u.degree
  let b : Div := (a.1/n, fun i => a.2 i/n)
  have e : a = n • b := Prod.ext (Int.mul_ediv_cancel' (k degMap)).symm
    (funext fun i => (Int.mul_ediv_cancel' (k (entryMap i))).symm)
  have d := u.degree
  have t := u.square
  have r := u.orth
  rw [e] at d t r
  rw [norm_scale] at t
  rw [Kdot,pair_scale] at r
  change 0 < n * b.1 at d
  rw [e,map_zsmul] at y
  change n * c b = n at y
  refine ⟨b,⟨⟨pos_of_mul_pos_right d z.le,?_,?_⟩,c,?_⟩,n,z,e⟩
  · exact (mul_eq_zero.mp t).resolve_left (pow_ne_zero _ z.ne')
  · exact (mul_eq_zero.mp r).resolve_left z.ne'
  exact mul_left_cancel₀ z.ne' (y.trans (mul_one n).symm)

end
end EPI.Incidence.Coble
