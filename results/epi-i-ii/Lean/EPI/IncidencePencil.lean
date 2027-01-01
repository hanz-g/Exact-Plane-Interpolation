import EPI.IncidenceDual

/-! First-order differences of [u²+2 : u+εe]. Clearing the two unit denominators leaves exactly the orbit equation with an affine shift. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

variable {K : Type*} [Field K]

/-- The two denominators remain units. We clear them to stay inside the
ring of dual numbers. -/
def QuotientStep (u v : D K) (e target : K) : Prop :=
  IsUnit (u + eps e) ∧ IsUnit (v + eps e) ∧
  (u*u+2)*(v+eps e) - (v*v+2)*(u+eps e) = (u+eps e)*(v+eps e)*eps target

theorem pencil_factor (u v : D K) (e : K) :
    (u*u+2)*(v+eps e) - (v*v+2)*(u+eps e) =
      (u-v)*(u*v-2+(u+v)*eps e) := by
  ring

/-- For the orbit u v = 2 the new right-hand side is affine-linear
in the twelve prescribed velocities. -/
def targetOrbit (a b e y : K) := a*b*y/(a-b) - (a+b)*e

theorem quotient_step_iff {u v : D K} (a : u.fst ≠ 0) (b : v.fst ≠ 0)
    (n : u.fst ≠ v.fst) (e y : K) :
    QuotientStep u v e y ↔ u*v-2 = eps (targetOrbit u.fst v.fst e y) := by
  have h (z : D K) (p : z.fst ≠ 0) : IsUnit (z + eps e) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst,TrivSqZeroExt.fst_add]
    simpa [eps] using (isUnit_iff_ne_zero.mpr p)
  have w : IsUnit (u-v) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst,TrivSqZeroExt.fst_sub,isUnit_iff_ne_zero]
    exact sub_ne_zero.mpr n
  have t : (u.fst-v.fst) *
      (targetOrbit u.fst v.fst e y + (u.fst+v.fst)*e) = u.fst*v.fst*y := by
    rw [targetOrbit,sub_add_cancel,mul_div_cancel₀ _ (sub_ne_zero.mpr n)]
  have r : (u+eps e)*(v+eps e)*eps y = (u-v)*
      (eps (targetOrbit u.fst v.fst e y)+(u+v)*eps e) := by
    rw [scale_eps,scale_eps]
    have s : ∀ p q : K, eps p + eps q = eps (p+q) := by
      intro p q
      exact TrivSqZeroExt.ext (zero_add (0:K)) rfl
    rw [s,scale_eps,scalar_eps,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_sub]
    simpa only [eps,jet_fst,add_zero] using t.symm
  rw [QuotientStep,and_iff_right (h u a),and_iff_right (h v b),pencil_factor,r,
    w.mul_right_inj,add_left_inj]

end
end EPI.Incidence
