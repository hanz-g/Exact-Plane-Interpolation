import EPI.FastCurveShift
import EPI.FastCurveDivide

/-! Degree and reduction bounds in the next weight. The leading and trailing terms are included, so no boundary condition is lost. -/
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

def Bounded (k δ : ℕ) (W : Fin (m+1) → R K) : Prop :=
  ∀ i, (W i).totalDegree ≤ 6*(k+i.val)+δ

theorem next_coeff (h : ∀ i, Coeff π (Z i) (Z' i)) (t : ∀ i, Coeff π (Q i) (Q' i))
    (i : Fin (m+1+1)) : Coeff π (combineNext Z Q i) (combineNext Z' Q' i) := by
  apply (polynomialLink π).add
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last,Fin.snoc_last]; exact (polynomialLink π).zero
    rw [Fin.snoc_castSucc,Fin.snoc_castSucc];exact h _
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero,Fin.cons_zero];exact (polynomialLink π).zero
  rw [Fin.cons_succ,Fin.cons_succ];exact t _

theorem next_bound (v : Bounded k δ Z) (t : Bounded (k+1) δ Q) :
    Bounded k δ (combineNext Z Q) := by
  intro i
  apply (totalDegree_add _ _).trans
  apply max_le
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last,totalDegree_zero];omega
    rw [Fin.snoc_castSucc,Fin.val_castSucc]
    exact v _
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero,totalDegree_zero];omega
  rw [Fin.cons_succ,Fin.val_succ]
  have := t j
  omega

end
end EPI.Incidence.Coble.FastCurve
