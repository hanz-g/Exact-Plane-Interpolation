import EPI.SeamMomentsIsolate

/-! Reduce exact vanishing of both affine coefficients to the pure permutation statement modulo an annihilator. -/
namespace EPI.Incidence.Coble.Moments
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastSmooth EPI.Incidence.Coble.FastContacts
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} [Fintype ι] {f g : ι → A} {a b : A} {x : Point K}
variable {e : FieldOfDefinition →+* K} {n : ℕ}

variable {I : Ideal A} {d x₀ : A}

theorem clear_permutation (k : I.IsPrime) (l : Distinct f) (t : Distinct g)
    (r : Carries f g) : ∃ w : Equiv.Perm ι, ∃ d, d ∉ I ∧ ∀ i, d*(g i - f (w i)) = 0 := by
  obtain ⟨w,y⟩ := residual_permutation k t r
  choose a b c using fun i => isolate k l (r i) (y i)
  refine ⟨w,∏ i, a i,avoid_product k (fun i _ => b i),?_⟩
  intro i
  obtain ⟨z,p⟩ := dvd_prod_of_mem a (mem_univ i)
  rw [p,mul_comm (a i),mul_assoc,c,mul_zero]

theorem rigid_cleared (c : IsUnit (Fintype.card ι : A))
    (u : IsUnit (moment f 2)) (v : IsUnit (moment f 3))
    (w : Equiv.Perm ι) (l : ∀ i, d*(a*f i+b - f (w i)) = 0) :
    d*(a-1) = 0 ∧ d*b = 0 := by
  let φ := Ideal.Quotient.mk (annihilates d)
  have e (i) : (φ ∘ f) (w i) = φ a*(φ ∘ f) i + φ b := by
    have q : φ (a*f i + b - f (w i)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (l i)
    rw [map_sub,map_add,map_mul,sub_eq_zero] at q
    exact q.symm
  have k := c.map φ
  have r := u.map φ
  have s := v.map φ
  rw [map_natCast] at k
  rw [moment_map] at r s
  obtain ⟨m,n⟩ := rigid k r s w e
  have t : φ (a-1) = 0 := by rw [map_sub,m,map_one,sub_self]
  exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp t,Ideal.Quotient.eq_zero_iff_mem.mp n⟩
end
end EPI.Incidence.Coble.Moments
