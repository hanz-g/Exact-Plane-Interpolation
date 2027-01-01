import EPI.RosterAlgebraic
import EPIPaperIPairFrameExactDerivativeNormalization

/-! Restore the actual old characteristic-zero contact labels in the
(13.4) derivative comparison. The single intrinsic coefficient c at
the two branches remains the geometric input, not an assumed equality
of their normalized frame values. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open Polynomial EPIPaperI.PairFrameExactDerivativeNormalization
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev OriginalE0PairFrameLabel := Fin 5 × Fin 2 × Bool

/-- Exactly the existing five-character original E0 roster; this only
puts the already-verified branch label into the matrix's rotation/seed/side order. -/
def originalE0PairFrameParameter (e : OriginalE0PairFrameLabel) : K :=
  EPI.Roster.embed K (EPI.Roster.model.branch (e.2.2,e.2.1,e.1))

def originalE0PairFrameTotalContactProduct : K[X] :=
  ∏ e : OriginalE0PairFrameLabel, (X - C (originalE0PairFrameParameter K e))

theorem original_E0_pair_frame_parameter_read (g : Fin 5) (i : Fin 2) (s : Bool) :
    originalE0PairFrameParameter K (g,i,s) =
      EPI.Roster.embed K (EPI.Roster.model.branch (s,i,g)) := rfl

private theorem pair_frame_square_fibers :
    Function.Injective (fun e : OriginalE0PairFrameLabel => (originalE0PairFrameParameter K e)^2) ∧
      ∀ e : OriginalE0PairFrameLabel, originalE0PairFrameParameter K e ≠ 0 := by
  constructor
  · intro e f h
    have ht : ((e.2.2,e.2.1,e.1) : ActualE0BranchIndex) = (f.2.2,f.2.1,f.1) :=
      EPI.Roster.model_separated K h
    exact Prod.ext (congrArg (fun j : ActualE0BranchIndex => j.2.2) ht)
      (Prod.ext (congrArg (fun j : ActualE0BranchIndex => j.2.1) ht)
        (congrArg (fun j : ActualE0BranchIndex => j.1) ht))
  · intro e
    exact EPI.Roster.model.branch_nonzero (EPI.Roster.embed K)
      (EPI.Roster.embed_injective K) (e.2.2,e.2.1,e.1)

def originalOtherEighteenContactProduct (g : Fin 5) (i : Fin 2) : K[X] :=
  ∏ e ∈ ((Finset.univ : Finset OriginalE0PairFrameLabel).erase (g,i,false)).erase (g,i,true),
      (X - C (originalE0PairFrameParameter K e))

theorem original_contact_product_exact_pair_split (g : Fin 5) (i : Fin 2) :
    let x := originalE0PairFrameParameter K
    originalE0PairFrameTotalContactProduct K =
      ((X-C (x (g,i,false)))*(X-C (x (g,i,true)))) * originalOtherEighteenContactProduct K g i := by
  dsimp only
  let e₀ : OriginalE0PairFrameLabel := (g,i,false)
  let e₁ : OriginalE0PairFrameLabel := (g,i,true)
  let x := originalE0PairFrameParameter K
  let f : OriginalE0PairFrameLabel → K[X] := fun e => X-C (x e)
  have h₀ : e₀ ∈ (Finset.univ : Finset OriginalE0PairFrameLabel) := Finset.mem_univ _
  have h₁ : e₁ ∈ (Finset.univ : Finset OriginalE0PairFrameLabel).erase e₀ := by
    exact Finset.mem_erase.mpr ⟨by simp [e₁,e₀], Finset.mem_univ _⟩
  change (∏ e, f e) = (f e₀ * f e₁) * ∏ e ∈ (Finset.univ.erase e₀).erase e₁, f e
  rw [← Finset.mul_prod_erase _ _ h₀, ← Finset.mul_prod_erase _ _ h₁, mul_assoc]

theorem original_contact_other_eighteen_nonzero
    (g : Fin 5) (i : Fin 2) (s : Bool) :
    (originalOtherEighteenContactProduct K g i).eval
      (originalE0PairFrameParameter K (g,i,s)) ≠ 0 := by
  let x := originalE0PairFrameParameter K
  have hinj : Function.Injective x := fun _ _ h =>
    (pair_frame_square_fibers K).1 (congrArg (fun z : K => z^2) h)
  rw [originalOtherEighteenContactProduct, Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro e he
  have h₁ := (Finset.mem_erase.mp he).1
  have h₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
  have he' : (g,i,s) ≠ e := by
    cases s
    · exact Ne.symm h₀
    · exact Ne.symm h₁
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr (hinj.ne he')

/-- The exact E0 first-coordinate factors are a² and b². These are
nonzero at every original contact. No new weights or relabeling. -/
theorem original_twenty_contact_pair_frame_normalized
    (g : Fin 5) (i : Fin 2) (t varpi j : ℕ) (c va vb : K)
    (hj : 2*j ≤ t)
    (hcoeff :
      let a := originalE0PairFrameParameter K (g,i,false)
      let b := originalE0PairFrameParameter K (g,i,true)
      let R := originalOtherEighteenContactProduct K g i
      va = c * ((a-b)^(t-2*j) * (a^2)^varpi * (R.eval a)^t) ∧
      vb = c * ((b-a)^(t-2*j) * (b^2)^varpi * (R.eval b)^t)) :
    let x := originalE0PairFrameParameter K
    let P := originalE0PairFrameTotalContactProduct K
    let a := x (g,i,false)
    let b := x (g,i,true)
    va / ((P.derivative.eval a)^t * (a^2)^varpi) =
      vb / ((P.derivative.eval b)^t * (b^2)^varpi) := by
  let x := originalE0PairFrameParameter K
  let a := x (g,i,false)
  let b := x (g,i,true)
  let R := originalOtherEighteenContactProduct K g i
  have hs := pair_frame_square_fibers K
  have hab : a ≠ b := by
    intro h
    have h₀ := hs.1 (congrArg (fun z : K => z^2) h)
    exact Bool.false_ne_true (congrArg (fun e : OriginalE0PairFrameLabel => e.2.2) h₀)
  change va / (((originalE0PairFrameTotalContactProduct K).derivative.eval a)^t * (a^2)^varpi) =
    vb / (((originalE0PairFrameTotalContactProduct K).derivative.eval b)^t * (b^2)^varpi)
  have hP : originalE0PairFrameTotalContactProduct K = ((X-C a)*(X-C b))*R :=
    original_contact_product_exact_pair_split K g i
  rw [hP]
  exact pair_frame_normalization a b (a^2) (b^2) c va vb R t varpi j hab
    (original_contact_other_eighteen_nonzero K g i false)
    (original_contact_other_eighteen_nonzero K g i true)
    (pow_ne_zero 2 (hs.2 (g,i,false))) (pow_ne_zero 2 (hs.2 (g,i,true))) hj
    hcoeff.1 hcoeff.2

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
