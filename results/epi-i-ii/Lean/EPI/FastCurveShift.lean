import EPI.FastCurveCount

/-! Reassembling all the divisions increases the common weight by one and leaves the generic equation unchanged. -/
namespace EPI.Incidence.Coble.FastCurve
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {S : Finset (Fin 9)} {δ : ℕ}
variable {i : Fin 9} {z : Pairs}
variable {W : Fin (m+1) → R K} {W' : Fin (m+1) → R L}
variable {b' : R L} {b₁ : R K}

variable {k : ℕ} {H₀ : H 3 K}
variable {Z : Fin (m+1) → R K} {α β : Seam.Rat K}
variable {Z' : Fin (m+1) → R L} {Q : Fin (m+1) → R K} {Q' : Fin (m+1) → R L}

def combineNext (P Q : Fin (m+1) → A) (i : Fin (m+1+1)) :=
  Fin.snoc (α:=fun _ => A) P 0 i + Fin.cons (α:=fun _ => A) 0 Q i

theorem snoc_value (j : R K) (h : K) (W : Fin (m+1) → R K) :
    assemble j h (Fin.snoc (α:=fun _ => R K) W 0) = j * assemble j h W := by
  rw [assemble,assemble,eval_poly,eval_poly,Fin.sum_univ_castSucc,mul_sum,Fin.snoc_last,
    zero_mul,zero_mul,add_zero]
  apply sum_congr rfl
  intro i _
  have r : i.castSucc.rev.val = i.rev.val + 1 := by
    have y := BiranII.rev_total i
    have b := BiranII.rev_total i.castSucc
    rw [Fin.val_castSucc] at b
    omega
  rw [Fin.snoc_castSucc,r,pow_succ,Fin.val_castSucc]
  ring

theorem cons_value (j : R K) (h : K) (W : Fin (m+1) → R K) :
    assemble j h (Fin.cons (α:=fun _ => R K) 0 W) = C h * assemble j h W := by
  rw [pop,Fin.cons_zero,zero_mul,zero_add]
  rw [show rest (Fin.cons (α:=fun _ => R K) 0 W) = W by funext i;exact Fin.cons_succ ..]

theorem next_value (t : ∀ i, W i = j * Z i + C h₀ * Q i) :
    assemble j h₀ (combineNext Z Q) = assemble j h₀ W := by
  let A := Fin.snoc (α:=fun _ => R K) Z 0
  let B := Fin.cons (α:=fun _ => R K) 0 Q
  have l : assemble j h₀ (combineNext Z Q) = assemble j h₀ A + assemble j h₀ B := by
    simp only [assemble,eval_poly,combineNext,A,B,add_mul,sum_add_distrib]
  rw [l,snoc_value,cons_value,assemble,assemble,assemble,eval_poly,eval_poly,eval_poly,
    mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [t]
  ring

end
end EPI.Incidence.Coble.FastCurve
