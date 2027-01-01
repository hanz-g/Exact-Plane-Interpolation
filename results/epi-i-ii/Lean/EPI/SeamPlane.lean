import EPI.SeamCoefficients

/-! The uniform trace convention, including the line as layer zero. Multiplying every restriction by the product of the eighteen branch factors removes the negative exponent at the start. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

def Planar (x : Point K) (n : ℕ) (f p : R K) :=
  f ∈ sections (site x) (layer n 1) ∧
    ∃ F : H 3 K, F.IsHomogeneous (6*n+1) ∧ affine F = f ∧
      Cusp.finite x * pull x F = axis K * (Cusp.finite x ^ 2)^n * p

theorem first (x : Point K) : Planar x 0 (X 0) (old x 1 0) := by
  refine ⟨mem_sections.mpr ⟨by simp [layer,systemClass],fun i => ?_⟩,
    X 1,isHomogeneous_X _ _,by simp [affine],?_⟩
  · by_cases r : i = 0
    · subst i
      change X (0:Fin 2) ∈ markedIdeal (site x 0)^1
      rw [mem_one,first_site,eval_X]
      rfl
    simp [layer,systemClass,ordersOf,r]
  rw [pull_X,factor_y,old,pow_zero]
  simp only [map_one,map_zero,one_mul,zero_mul,add_zero,mul_one,axis]
  ring

theorem higher [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) (n : ℕ)
    (h : p.IsHomogeneous 22) : ∃ f, Planar (point e) (n+1) f p := by
  obtain ⟨f,k,F,t,l,b⟩ := binary_onto e n h
  refine ⟨f,k,F,t,l,?_⟩
  rw [b,pow_one,← pow_mul,show 2*(n+1)-1=2*n+1 by omega,
    show 2*(n+1)=2*n+1+1 by omega,pow_succ _ (2*n+1)]
  ring

theorem Planar.unique (u : Planar x n f p) (t : Planar x n f q) : p = q := by
  obtain ⟨_,F,h,rfl,b⟩ := u
  obtain ⟨_,G,a,r,y⟩ := t
  rw [affine_unique a h r] at y
  exact mul_left_cancel₀ (mul_ne_zero (axis_nonzero K)
    (pow_ne_zero _ (pow_ne_zero _ (finite_ne x)))) (b.symm.trans y)

end
end EPI.Incidence.Coble.Seam
