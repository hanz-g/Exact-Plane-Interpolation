import EPI.SeamNodeLocalInverse

/-! Two charts of the seam blowup. The fast or slow equation factors by the exceptional power even on nonreduced test algebras. -/
namespace EPI.Incidence.Coble.NodeLocal
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {m : ℕ} {J : Bin A} {D : Fin (m+1) → Bin A}
variable {h u v : A}

def layerValue (D : Fin (m+1) → Bin A) (a b : A) : Bin A :=
  atPair (C a) (C b) (Seam.polynomial D)

theorem layer_map (σ : A →+* B) (D : Fin (m+1) → Bin A) (a b : A) :
    MvPolynomial.map σ (layerValue D a b) =
      layerValue (MvPolynomial.map σ ∘ D) (σ a) (σ b) := by
  simp only [layerValue,eval_poly,map_sum,map_mul,map_pow,map_C,Function.comp_apply]

theorem layer_center (D : Fin (m+1) → Bin A) : layerValue D 1 0 = D 0 := by
  rw [layerValue,map_one,map_zero,Seam.leading]

theorem layer_eval (D : Fin (m+1) → Bin A) (x : Fin 2 → A) (a b : A) :
    eval x (layerValue D a b) =
      atPair a b (Seam.polynomial (fun i => eval x (D i))) := by
  simp only [layerValue,eval_poly,map_sum,map_mul,map_pow,eval_C]

theorem layer_scale (D : Fin (m+1) → Bin A) (t a b : A) :
    layerValue D (t*a) (t*b) = C (t^m) * layerValue D a b := by
  simp only [layerValue,eval_poly,map_mul,map_pow,mul_pow,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have k : i.rev.val + i.val = m := by simp only [Fin.val_rev];omega
  conv_rhs => lhs;rw [← k,pow_add]
  ring

theorem seam_factor (D : Fin (m+1) → Bin A) (x : Fin 2 → A) (k : eval x J * v = h) :
    eval x (atPair J (C h) (Seam.polynomial D)) =
      eval x J ^ m * eval x (layerValue D 1 v) := by
  have e := congrArg (eval x) (layer_scale D (eval x J) 1 v)
  rw [mul_one,k,map_mul,eval_C] at e
  rw [← e]
  simp only [layerValue,eval_poly,map_sum,map_mul,map_pow,eval_C]

theorem bridge_factor (D : Fin (m+1) → Bin A) (x : Fin 2 → A) (k : h * u = eval x J) :
    eval x (atPair J (C h) (Seam.polynomial D)) =
      h ^ m * eval x (layerValue D u 1) := by
  have e := congrArg (eval x) (layer_scale D h u 1)
  rw [mul_one,k,map_mul,eval_C] at e
  rw [← e]
  simp only [layerValue,eval_poly,map_sum,map_mul,map_pow,eval_C]

end
end EPI.Incidence.Coble.NodeLocal
