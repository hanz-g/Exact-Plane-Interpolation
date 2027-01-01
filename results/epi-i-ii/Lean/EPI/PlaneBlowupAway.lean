import EPI.PlaneBlowupMotion

/-! A singularity away from the exceptional divisor descends to a singularity of the original plane curve. Only the designated centers on the other charts need to be excluded. -/
namespace EPI.Incidence.Coble.PlaneBlowup
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {i a : Fin 2} {m : ℕ} {P₀ : Bin A} {b : A}
variable {w₀ v₀ : Fin 2 → K} {t₀ : K}

theorem strict_value (i : Fin 2) (w : Fin 2 → K) (b : q ∈ markedIdeal p ^ m) :
    eval (source p i w) q = w 0 ^ m * eval w (strict p i m q) := by
  rw [← polar_value,strict_factor _ b,map_mul,map_pow,eval_X]

theorem strict_diff (i : Fin 2) (w v : Fin 2 → K) (b : q ∈ markedIdeal p ^ m)
    (a : eval w (strict p i m q) = 0) :
    Image.diff (source p i w) q (push i w v) =
      w 0 ^ m * Image.diff w (strict p i m q) v := by
  rw [← chain,strict_factor _ b,diff_mul,a,zero_mul,add_zero,map_pow,eval_X]

theorem descends (b : q ∈ markedIdeal p ^ m) (r : w₀ 0 ≠ 0)
    (h : Singular w₀ (strict p i m q)) : Singular (source p i w₀) q := by
  refine ⟨by rw [strict_value i _ b,h.1,mul_zero],fun j => ?_⟩
  rw [← diff_at_basis]
  obtain ⟨v,hv⟩ := push_onto i r (Pi.single j 1)
  rw [← hv,strict_diff i _ v b h.1,diff_zero h.2,LinearMap.zero_apply,mul_zero]

theorem shift_value (p : K × K) (q : R K) (w : Fin 2 → K) :
    eval w (shift p q) = eval (w + markCoordinate p) q := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [shift_C,eval_C,eval_C]
  | add f g h l => rw [map_add,map_add,h,l,map_add]
  | mul_X f j h => rw [map_mul,map_mul,h,shift_X,map_add,eval_X,eval_C,map_mul,eval_X,Pi.add_apply]

theorem shift_partial (p : K × K) (q : R K) (j : Fin 2) :
    pderiv j (shift p q) = shift p (pderiv j q) := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [shift_C,pderiv_C,map_zero]
  | add f g h l => rw [map_add,map_add,h,l,map_add,map_add]
  | mul_X f k h =>
    have a : pderiv j (shift p (X k)) = shift p (pderiv j (X k)) := by
      rw [shift_X,map_add,pderiv_C,add_zero,pderiv_X]
      simp [Pi.single_apply,apply_ite (shift p)]
    rw [map_mul,pderiv_mul,h,a,pderiv_mul,map_add,map_mul,map_mul]

theorem shift_diff (p : K × K) (q : R K) (w v : Fin 2 → K) :
    Image.diff w (shift p q) v = Image.diff (w + markCoordinate p) q v := by
  simp only [Image.diff,LinearMap.coe_mk,AddHom.coe_mk,shift_partial,shift_value]

end
end EPI.Incidence.Coble.PlaneBlowup
