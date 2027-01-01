import EPI.WeightedGraph
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination

/-! §13.4, the literal squared branch polynomial for the original
characteristic-zero roster. The same polynomial P is already used by
the rectangle certificate; nothing is reindexed without readback. -/

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- The exact contact function used by the original lifted rectangle
matrix. Its argument order is rotation, seed, side. -/
def originalSexticOppositeContact : EPI.Sextic.Sample.Contact → K :=
  EPI.Roster.embed K ∘ EPI.Roster.point

theorem originalSexticOppositeContact_read (j : Fin 5) (i : Fin 2) (s : Bool) :
    originalSexticOppositeContact K (j,i,s) = EPI.Roster.embed K (EPI.Roster.model.branch (s,i,j)) :=
  rfl

/-- The base polynomial `P₂(z)=∏(z-a²)` of (13.5), using all twenty
actual original characteristic-zero parameters. -/
def originalSexticSquaredBranchProduct : K[X] :=
  Finset.univ.prod (fun e : EPI.Sextic.Sample.Contact => X - C ((originalSexticOppositeContact K e)^2))

/-- The actual polynomial equality identifying the two determinant bases. -/
theorem originalSexticSquaredBranchProduct_comp :
    (originalSexticSquaredBranchProduct K).comp ((X : K[X])^2) =
      EPI.Roster.product (originalSexticOppositeContact K) *
        EPI.Roster.Rect.reflected (originalSexticOppositeContact K) := by
  rw [originalSexticSquaredBranchProduct, Polynomial.prod_comp,
    EPI.Roster.product, EPI.Roster.Rect.reflected_eq, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_neg, map_pow]
  ring

omit [IsAlgClosed K] in
private theorem square_comp_injective :
    Function.Injective (fun p : K[X] => p.comp ((X : K[X])^2)) := by
  intro p q h
  change p.comp ((X : K[X])^2) = q.comp ((X : K[X])^2) at h
  have hzero : (p-q).comp ((X : K[X])^2) = 0 := by
    rw [Polynomial.sub_comp, h, sub_self]
  rcases Polynomial.comp_eq_zero_iff.mp hzero with hp | hx
  · exact sub_eq_zero.mp hp
  · exfalso
    have hc := congrArg (fun f : K[X] => f.coeff 2) hx.2
    norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_C] at hc

private theorem polynomial_parity {R : Type*} [CommRing R] (p : R[X]) :
    ∃ A B : R[X], A.comp (X^2) + X*B.comp (X^2) = p := by
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro c
    exact ⟨C c, 0, by simp⟩
  · intro f g hf hg
    obtain ⟨A,B,hAB⟩ := hf
    obtain ⟨D,E,hDE⟩ := hg
    refine ⟨A+D, B+E, ?_⟩
    rw [Polynomial.add_comp, Polynomial.add_comp, mul_add]
    linear_combination hAB + hDE
  · intro n c hn
    obtain ⟨A,B,hAB⟩ := hn
    refine ⟨X*B,A,?_⟩
    rw [Polynomial.mul_comp, Polynomial.X_comp]
    have hstep : X^2 * B.comp (X^2) + X * A.comp (X^2) =
        (A.comp (X^2) + X * B.comp (X^2)) * X := by ring
    rw [hstep, hAB, pow_succ, mul_assoc]

/-- Both parity halves of the actual P², and the actual determinant
identity over the original base variable z. -/
theorem originalSexticParityDeterminant :
    ∃ A B : K[X],
      A.comp (X^2) + X*B.comp (X^2) = (EPI.Roster.product (originalSexticOppositeContact K))^2 ∧
      A^2-X*B^2 = (originalSexticSquaredBranchProduct K)^2 := by
  let P : K[X] := EPI.Roster.product (originalSexticOppositeContact K)
  obtain ⟨A,B,hAB⟩ := polynomial_parity (P^2)
  refine ⟨A,B,hAB,?_⟩
  have hh := congrArg (fun f : K[X] => f.comp (-X)) hAB
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.comp_assoc, neg_sq] at hh
  have hrev : A.comp (X^2) - X*B.comp (X^2) =
      (EPI.Roster.Rect.reflected (originalSexticOppositeContact K))^2 := by
    change A.comp (X^2) - X*B.comp (X^2) = (P.comp (-X))^2
    rw [← hh]
    ring
  apply square_comp_injective K
  simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.X_comp]
  rw [originalSexticSquaredBranchProduct_comp]
  calc
    _ = (A.comp (X^2) + X*B.comp (X^2)) * (A.comp (X^2) - X*B.comp (X^2)) := by ring
    _ = _ := by
      exact (congrArg₂ (fun f g : K[X] => f*g) hAB hrev).trans
        (mul_pow P (EPI.Roster.Rect.reflected (originalSexticOppositeContact K)) 2).symm

/-- The same original x-coordinates give twenty distinct square fibers
and no zero fiber. -/
theorem originalSexticOppositeSquareFibers :
    Function.Injective (fun e : EPI.Sextic.Sample.Contact => (originalSexticOppositeContact K e)^2) ∧
      ∀ e : EPI.Sextic.Sample.Contact, originalSexticOppositeContact K e ≠ 0 := by
  constructor
  · intro e f h
    have he : (e.2.2,e.2.1,e.1) = (f.2.2,f.2.1,f.1) := EPI.Roster.model_separated K h
    exact Prod.ext (congrArg (fun i : ActualE0BranchIndex => i.2.2) he)
      (Prod.ext (congrArg (fun i : ActualE0BranchIndex => i.2.1) he)
        (congrArg (fun i : ActualE0BranchIndex => i.1) he))
  · intro e
    exact EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K)
      (e.2.2,e.2.1,e.1)

end EPIPaperISexticProj.E0AlgebraicSpecialization
