import EPI.CobleTable

/-! The signed ten-point intersection lattice of the marked plane. Entries of the second component are subtracted exceptional coefficients. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

abbrev Div := ℤ × (Ten → ℤ)

def pair (a b : Div) := a.1 * b.1 - ∑ i, a.2 i * b.2 i
def canonical : Div := (-3,fun _ => -1)
def J : Div := (6,fun _ => 2)
def Kdot (a : Div) := pair a canonical
def norm (a : Div) := pair a a
def projection (a : Div) := a + Kdot a • canonical
def Future (a : Div) := 0 < a.1 ∧ 0 ≤ norm a
def Cone (a : Div) := a = 0 ∨ Future a

structure Root (a : Div) : Prop where
  orth : Kdot a = 0
  neg : norm a = -2

variable (a b c : Div)

theorem commute : pair a b = pair b a := by simp [pair,mul_comm]

@[simp] theorem pair_add : pair (a+b) c = pair a c + pair b c := by
  simp [pair,add_mul,sum_add_distrib]
  ring

@[simp] theorem add_pair : pair a (b+c) = pair a b + pair a c := by
  rw [commute,pair_add,commute b,commute c]

@[simp] theorem pair_neg : pair (-a) b = -pair a b := by
  simp [pair,sum_neg_distrib]
  ring

@[simp] theorem neg_pair : pair a (-b) = -pair a b := by rw [commute,pair_neg,commute]

@[simp] theorem pair_scale (z : ℤ) : pair (z • a) b = z * pair a b := by
  simp [pair,mul_sub,mul_assoc,mul_sum]

@[simp] theorem scale_pair (z : ℤ) : pair a (z • b) = z * pair a b := by
  rw [commute,pair_scale,commute]

theorem k_formula : Kdot a = (∑ i, a.2 i) - 3*a.1 := by
  simp [Kdot,pair,canonical,sum_neg_distrib]
  ring

theorem norm_formula : norm a = a.1^2 - ∑ i, a.2 i ^ 2 := by simp [norm,pair,pow_two]

theorem norm_add : norm (a+b) = norm a + norm b + 2*pair a b := by
  simp only [norm,pair_add,add_pair,commute b a]
  ring

@[simp] theorem norm_neg : norm (-a) = norm a := by simp [norm]

@[simp] theorem canonical_square : pair canonical canonical = -1 := by
  simp [pair,canonical,Ten]

theorem orthogonal : Kdot (projection a) = 0 := by
  rw [projection,Kdot,pair_add,pair_scale,canonical_square]
  unfold Kdot
  ring

theorem projected_square : norm (projection a) = norm a + (Kdot a)^2 := by
  simp only [projection,norm,pair_add,add_pair,pair_scale,scale_pair,canonical_square,
    commute canonical a,Kdot]
  ring

theorem marked_J : J = (-2:ℤ) • canonical := by
  ext <;> simp [J,canonical]

theorem project_J : projection J = 0 := by
  rw [projection,Kdot,marked_J,pair_scale,canonical_square,← add_smul]
  norm_num

end
end EPI.Incidence.Coble
