import EPI.SeamLocalDiskFixed

/-! Specialization, evaluation and differentiation of the actual finite normal equation on a slice. -/
namespace EPI.Incidence.Coble.LocalDisk
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet EPI.Incidence.Coble.NodeLocal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {m : ℕ} {J : Bin A} {D : Fin (m+1) → Bin A}
variable {h u v : A}

variable {i : Fin 2} {t r : K} {s : A} {E : Fin (m+1) → Bin K}

def cylinder (i : Fin 2) (a : A) (D : Fin (m+1) → Bin A) :=
  ∑ j, freeze i a (D j) * X 0 ^ j.rev.val

theorem cylinder_map (ρ : A →+* K) (i : Fin 2) (a : A) (D : Fin (m+1) → Bin A) :
    MvPolynomial.map ρ (cylinder i a D) = cylinder i (ρ a) (MvPolynomial.map ρ ∘ D) := by
  simp only [cylinder,map_sum,map_mul,freeze_map,map_pow,map_X,Function.comp_apply]
  rfl

theorem cylinder_value (i : Fin 2) (a : A) (D : Fin (m+1) → Bin A) (y : Fin 2 → A) :
    eval y (cylinder i a D) = eval (graft i a (y 1)) (layerValue D (y 0) 1) := by
  simp only [cylinder,map_sum,map_mul,freeze_value,map_pow,eval_X,layer_eval,eval_poly,
    one_pow,mul_one]

theorem fixed_partial (i : Fin 2) (r : K) (f : Bin K) :
    pderiv 0 (freeze i r f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [freeze_C,pderiv_C]
  | add f g l k => rw [map_add,map_add,l,k,add_zero]
  | mul_X f j l =>
    rw [map_mul,pderiv_mul,l,freeze_X]
    split <;> simp

theorem cylinder_partial (i : Fin 2) (z : Fin 2 → K) (E : Fin (m+1) → Bin K) (t : K) :
    eval ![t,z i.rev] (pderiv 0 (cylinder i (z i) E)) =
      atPair t 1 (pderiv 0 (fiberAt z E)) := by
  simp only [cylinder,map_sum,pderiv_mul,fixed_partial,pderiv_pow,pderiv_X_self,
    zero_mul,zero_add,mul_one,map_mul,map_natCast,map_pow,eval_X,freeze_value,
    Matrix.cons_val_zero,Matrix.cons_val_one,graft_eta,fiberAt,binary_prime,one_pow,mul_one,
    mul_assoc]

theorem at_pole (i : Fin 2) (z : Fin 2 → K) (E : Fin (m+1) → Bin K) (t : K) :
    eval ![t,z i.rev] (cylinder i (z i) E) = atPair t 1 (fiberAt z E) := by
  rw [cylinder_value,Matrix.cons_val_one,Matrix.cons_val_zero,graft_eta,layer_eval]
  rfl

end
end EPI.Incidence.Coble.LocalDisk
