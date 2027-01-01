import EPI.FastSmoothTrace

/-! At a finite branch, dividing each affine numerator by its vanishing linear form gives the projected projective velocity. The determinant condition on the two branches is exactly independence of those directions. -/
namespace EPI.Incidence.Coble.FastSmooth
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {m : ℕ} {D : Fin (m+1) → H n K} {E : Fin (m+1) → H n L}
variable {t : K} {k : Fin n}
variable {x₀ : Point K} {r₀ w₁ : Levels → R K} {y₀ : Fin 2 → K}
variable {A₀ B₀ C₀ D₀ k₀ k₁ : K} {q₀ Q₀ : Bin K}
variable {w₂ g₂ : Levels → R L} {g₁ : Levels → R K}
variable {old moved : Ten → L × L} {S : Fin 3 → L}
variable {i₀ : Fin 2} {p₁ : K × K} {w₀ v₀ : Fin 2 → K}
variable {t₁ : Deformation π}
variable {k₁₀ : Ten}
variable {j₀ : Levels}
variable {s₀ : Data K} {s₁ : Data L} {i : Fin 2}
variable {H₀ : Bin K} {Y₀ : Fin 2 → Bin K}
variable {a₀ : Fin 9} {b₀ : Bool} {Y₁ : Bool → Fin 2 → Bin K}

def projected (p : K × K) (v : Fin 3 → K) (i : Fin 2) :=
  v i.succ - markCoordinate p i * v 0

theorem Factors.velocity
    (g : Factors x₀ p (Cusp.linear x₀ (a₀,b₀)) Y₀) :
    branchRay Y₀ (Cusp.spot x₀ (a₀,b₀)) = projected p (Image.velocity x₀ (some a₀,b₀)) := by
  funext k
  let r := (some a₀,b₀)
  have t := follows x₀ (branch x₀ r) (Image.run r) (originAt p k)
  have l : wedge (Image.run r) (branch x₀ r) = 1 := by simp [r,Image.run,branch,wedge]
  have c (b : K) : Image.diff (Image.atPair x₀ (branch x₀ r)) (C b) (Image.velocity x₀ r) = 0 :=
    by simp [Image.diff]
  rw [g k,show Cusp.linear x₀ (a₀,b₀) = vanishAt (branch x₀ r) from rfl,diff_mul,
    vanish_self,diff_vanish,l,mul_one,zero_mul,zero_add,originAt,diff_sub,diff_mul,
    diff_x,diff_x,eval_C] at t
  change _ = _ - (_ + _ * Image.diff _ _ (Image.velocity x₀ r)) at t
  rw [c,mul_zero,add_zero] at t
  exact t

theorem projection_det (p : K × K) (a : K) (u v : Fin 3 → K) :
    Marked.determinant (a • planePoint p) u v = a * wedge (projected p u) (projected p v) := by
  have r (w : Fin 3 → K) : w = ![w 0,w 1,w 2] := by funext i;fin_cases i <;> rfl
  conv_lhs => rw [r (a • planePoint p),r u,r v,Marked.rows]
  simp [planePoint,wedge,projected,show markCoordinate p 0 = p.1 from rfl,
    show markCoordinate p 1 = p.2 from rfl]
  ring

theorem independent_rays (e : FieldOfDefinition →+* K) (a : Fin 9)
    (h : ∀ b, Factors (point e) (site (point e) (FastCurve.indexOf a))
      (Cusp.linear (point e) (a,b)) (Y₁ b)) :
    wedge (branchRay (Y₁ false) (Cusp.spot (point e) (a,false)))
      (branchRay (Y₁ true) (Cusp.spot (point e) (a,true))) ≠ 0 := by
  rw [(h false).velocity,(h true).velocity]
  have s := branch_det (opens e) (some a)
  have l := Coble.homogeneous e (FastCurve.indexOf a)
  rw [FastCurve.ordered_index] at l
  change Image.mark (point e) (some a) = _ • planePoint (site (point e) (FastCurve.indexOf a)) at l
  rw [l,projection_det] at s
  exact right_ne_zero_of_mul s

end
end EPI.Incidence.Coble.FastSmooth
