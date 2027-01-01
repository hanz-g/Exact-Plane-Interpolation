import EPI.FastContactsFirst

/-! The point with last coordinate one comes from the original residual contact parameter. The normalized line chart loses no point outside the marks. -/
namespace EPI.Incidence.Coble.FastContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

open FastCurve
variable {b₀ b₁ : Bool} {Y : Fin 2 → Bin K}

def present (z : Fin 2 → K) : Fin 3 → K := ![z 0,z 1,1]

theorem presents (o : Marked.Open x₀) (h : EPI.Incidence.value Marked.system x₀ = 0)
    (k : Fin 4) : present (lineSpot x₀ k) = (boundary x₀ k 1)⁻¹ • residualPoint x₀ k := by
  have l : residualPoint x₀ k = ![boundary x₀ k 0,0,boundary x₀ k 1] := by
    change onLine x₀ (Term.atPoint x₀ (anchor k)) = _
    rw [Marked.evaluate,show Term.atPoint x₀ (Marked.Y (anchor k)) = 0 from line_eq h k]
    rfl
  have u : boundary x₀ k 1 ≠ 0 := o.line k
  rw [l]
  funext i
  fin_cases i <;> simp [present,lineSpot,div_eq_mul_inv,mul_comm,u]

theorem line_covered [CharZero K] (e : FieldOfDefinition →+* K) (l : Equation (point e) F)
    {P : Fin 3 → K} (h : ¬ OnMark (point e) P) (a : eval P F = 0) (b : P 1 = 0) :
    ∃! k, P = P 2 • present (lineSpot (point e) k) := by
  have n : P 2 ≠ 0 := fun v => h (on_origin e b v)
  have p : P = P 2 • present ![P 0 / P 2,0] := by
    funext i
    fin_cases i <;> simp [present,b,mul_div_cancel₀ _ n]
  have u := a
  rw [p,l.degree.eval_smul] at u
  have y : eval ![P 0 / P 2,0] (lastPlane K F) = 0 := by
    rw [last_eval]
    exact (mul_eq_zero.mp u).resolve_left (pow_ne_zero _ n)
  obtain ⟨k,hk⟩ := (line_test e l _).mp y
  have v : ![P 0 / P 2,0] = lineSpot (point e) k := by rw [hk];rfl
  refine ⟨k,p.trans (congrArg (fun z => P 2 • present z) v),fun j u => ?_⟩
  have t := congrFun u 0
  change P 0 = P 2 * lineSpot (point e) j 0 at t
  apply separate_line (opens e)
  rw [← v]
  funext i
  fin_cases i
  · exact (div_eq_iff n).mpr (t.trans (mul_comm ..)) |>.symm
  · rfl

end
end EPI.Incidence.Coble.FastContacts
