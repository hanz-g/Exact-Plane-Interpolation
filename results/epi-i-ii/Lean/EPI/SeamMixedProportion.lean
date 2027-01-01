import EPI.SeamMixedSpan

/-! Projective equivalence of unimodular pairs by a unit over an arbitrary ring. -/
namespace EPI.Incidence.Coble.MixedInverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet Image MvPolynomial
open EPI.Incidence.Coble.NormalBase
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable {e : FieldOfDefinition →+* K} {x : Point K} {j : Ten} {n : Node}
variable {p : K × K} {F G : H 3 K} {d : ℕ} {Q : Quartics (point e)}
variable {u v w : Fin 2 → A} {P R : Fin 3 → A} {a b c : A} {i k : Fin 2}
variable {I : Ideal A} {r s : Branch}

def Proportional {ι : Type*} (u v : ι → A) := ∃ a : A, IsUnit a ∧ u = a • v

theorem Proportional.refl {ι : Type*} (u : ι → A) : Proportional u u :=
  ⟨1,isUnit_one,(one_smul _ _).symm⟩

theorem Proportional.symm {ι : Type*} {v w : ι → A} (p : Proportional v w) :
    Proportional w v := by
  obtain ⟨a,g,h⟩ := p
  obtain ⟨b,k⟩ := isUnit_iff_exists_inv.mp g
  exact ⟨b,IsUnit.of_mul_eq_one_right _ k,by rw [h,smul_smul,mul_comm,k,one_smul]⟩

theorem Proportional.trans {ι : Type*} {v w z : ι → A} (p : Proportional v w)
    (q : Proportional w z) : Proportional v z := by
  obtain ⟨a,g,h⟩ := p
  obtain ⟨b,k,r⟩ := q
  exact ⟨a*b,g.mul k,by rw [h,r,smul_smul]⟩

theorem proportional_iff (p : IsCoprime (u 0) (u 1)) (q : IsCoprime (v 0) (v 1)) :
    Proportional u v ↔ u 0 * v 1 = u 1 * v 0 := by
  constructor
  · rintro ⟨t,_,rfl⟩
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  intro h
  obtain ⟨x,y,t⟩ := q
  let s := x*u 0+y*u 1
  have d : u = s • v := by
    funext k
    rw [Pi.smul_apply,smul_eq_mul]
    unfold s
    have g : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases g k with rfl|rfl
    · linear_combination - u 0 * t + y * h
    linear_combination - u 1 * t - x * h
  obtain ⟨a,b,l⟩ := p
  rw [d,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at l
  exact ⟨s,IsUnit.of_mul_eq_one (a*v 0+b*v 1) (by linear_combination l),d⟩
end
end EPI.Incidence.Coble.MixedInverse
