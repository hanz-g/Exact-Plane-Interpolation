import EPI.PlaneBlowupNative

/-! The differential of the coordinate map is onto away from the exceptional divisor, and the blowdown of such a point is not the center. -/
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

def source (p : K × K) (i : Fin 2) (w : Fin 2 → K) (k : Fin 2) :=
  w 0 * ray i (w 1) k + markCoordinate p k

def push (i : Fin 2) (w v : Fin 2 → K) (k : Fin 2) :=
  v 0 * ray i (w 1) k + w 0 * (if k = i then 0 else v 1)

theorem polar_value (p : K × K) (i : Fin 2) (w : Fin 2 → K) (q : R K) :
    eval w (blow p i q) = eval (source p i w) q := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [blow_C,eval_C,eval_C]
  | add f g h l => rw [map_add,map_add,h,l,map_add]
  | mul_X f k h =>
    rw [map_mul,map_mul,h,blow_X,map_mul,map_add,map_mul,eval_X,eval_C,eval_X]
    by_cases a : k = i <;> simp [source,ray,a]

theorem ray_diff (i k : Fin 2) (w v : Fin 2 → K) :
    eval w (ray i (X 1) k) = ray i (w 1) k ∧
    Image.diff w (ray i (X 1) k) v = if k = i then 0 else v 1 := by
  by_cases a : k = i
  · simp [ray,a,Image.diff]
  simp [ray,a,diff_x]

theorem push_X (p : K × K) (i k : Fin 2) (w v : Fin 2 → K) :
    Image.diff w (blow p i (X k)) v = push i w v k := by
  have d : Image.diff w (C (markCoordinate p k)) v = 0 := by simp [Image.diff]
  rw [blow_X,diff_add,d,add_zero,diff_mul,diff_x,eval_X,(ray_diff i k w v).1,
    (ray_diff i k w v).2,push]
  ring

theorem chain (p : K × K) (i : Fin 2) (w v : Fin 2 → K) (q : R K) :
    Image.diff w (blow p i q) v = Image.diff (source p i w) q (push i w v) := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [blow_C];simp [Image.diff]
  | add f g h l => rw [map_add,diff_add,h,l,diff_add]
  | mul_X f k h => rw [map_mul,diff_mul,h,push_X,polar_value,polar_value,diff_mul,diff_x]

theorem source_outside (p : K × K) (i : Fin 2) {w : Fin 2 → K} (r : w 0 ≠ 0) :
    source p i w ≠ markCoordinate p := by
  intro h
  have g := congrFun h i
  rw [source,ray_eq,mul_one,add_eq_right] at g
  exact r g

theorem push_onto (i : Fin 2) {w : Fin 2 → K} (r : w 0 ≠ 0) : Function.Surjective (push i w) := by
  intro y
  refine ⟨![y i,(y i.rev - y i*w 1)/w 0],?_⟩
  funext k
  fin_cases i <;> fin_cases k <;>simp [push,ray,mul_div_cancel₀ _ r]

end
end EPI.Incidence.Coble.PlaneBlowup
