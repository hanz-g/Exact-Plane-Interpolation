import EPI.ValuedArcSolution

/-! The two ordinary affine blowup charts. The radial coordinate is always the first variable, and the slope the second. -/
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

def ray (i : Fin 2) (t : A) (j : Fin 2) : A := if j = i then 1 else t

theorem ray_eq (i : Fin 2) (t : A) : ray i t i = 1 := by simp [ray]
theorem ray_rev (i : Fin 2) (t : A) : ray i t i.rev = t := by fin_cases i <;> simp [ray]
theorem ray_ne (i : Fin 2) (t : K) : ray i t ≠ 0 :=
  fun h => one_ne_zero ((ray_eq i t).symm.trans (congrFun h i))

def polarMap (i : Fin 2) : Bin A →+* Bin A :=
  eval₂Hom C (fun k => X 0 * ray i (X 1) k)

theorem polarMap_C (i : Fin 2) (x : A) : polarMap i (C x) = C x := eval₂Hom_C ..

theorem polarMap_X (i k : Fin 2) :
    polarMap i (X k : Bin A) = X 0 * ray i (X 1) k := eval₂Hom_X' ..

def blow (p : K × K) (i : Fin 2) : R K →+* R K :=
  (polarMap i).comp (shift p).toRingHom

theorem blow_C (p : K × K) (i : Fin 2) (x : K) : blow p i (C x) = C x := by
  change polarMap i (shift p (C x)) = _
  rw [shift_C,polarMap_C]

theorem blow_X (p : K × K) (i k : Fin 2) :
    blow p i (X k) = X 0 * ray i (X 1) k + C (markCoordinate p k) := by
  change polarMap i (shift p (X k)) = _
  rw [shift_X,map_add,polarMap_X,polarMap_C]

theorem blow_generator (p : K × K) (i j : Fin 2) :
    blow p i (markedGenerator p j) = X 0 * ray i (X 1) j := by
  rw [markedGenerator,map_sub,blow_X,blow_C,add_sub_cancel_right]

theorem axis_image (p : K × K) (i : Fin 2) :
    blow p i (markedGenerator p i) = X 0 := by rw [blow_generator,ray_eq,mul_one]

theorem other_image (p : K × K) (i : Fin 2) :
    blow p i (markedGenerator p i.rev) = X 0 * X 1 := by rw [blow_generator,ray_rev]

end
end EPI.Incidence.Coble.PlaneBlowup
