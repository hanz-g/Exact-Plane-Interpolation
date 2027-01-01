import Mathlib.RingTheory.Polynomial.Ideal

/-! The two literal polynomial ruling coordinates of the finite
Euler seam graph, with inner y and outer z. Its restriction is
the genuine evaluation z=y², including the full scheme kernel. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open scoped Polynomial
universe u
variable (K : Type u) [CommRing K]
abbrev eulerSquareGraphEval : (K[X])[X] →+* K[X] :=
  Polynomial.evalRingHom ((Polynomial.X : K[X])^2)

theorem eulerSquareGraphEval_y :
    (eulerSquareGraphEval K).comp (Polynomial.C : K[X]→+*(K[X])[X])=RingHom.id (K[X]) := by
  apply RingHom.ext
  intro a
  exact Polynomial.eval_C

theorem eulerSquareGraphEval_z :
    (eulerSquareGraphEval K).comp (Polynomial.mapRingHom (Polynomial.C : K→+*K[X]))=
      Polynomial.eval₂RingHom (Polynomial.C : K→+*K[X]) ((Polynomial.X : K[X])^2) := by
  let E : (K[X])[X] →+* K[X] := eulerSquareGraphEval K
  let p : K[X] →+* (K[X])[X] := Polynomial.mapRingHom (Polynomial.C : K→+*K[X])
  let q : K[X] →+* K[X] := Polynomial.eval₂RingHom (Polynomial.C : K→+*K[X]) ((Polynomial.X : K[X])^2)
  apply Polynomial.ringHom_ext
  · intro a
    change E (p (Polynomial.C a))=q (Polynomial.C a)
    have h₀ : p (Polynomial.C a)=Polynomial.C (Polynomial.C a) :=
      Polynomial.map_C (Polynomial.C : K→+*K[X])
    have h₁ : E (Polynomial.C (Polynomial.C a))=Polynomial.C a := Polynomial.eval_C
    have h₂ : q (Polynomial.C a)=Polynomial.C a :=
      Polynomial.eval₂_C (Polynomial.C : K→+*K[X]) _
    exact (congrArg (fun z : (K[X])[X] => E z) h₀).trans (h₁.trans h₂.symm)
  · change E (p Polynomial.X)=q Polynomial.X
    have h₀ : p Polynomial.X=Polynomial.X := Polynomial.map_X (Polynomial.C : K→+*K[X])
    have h₁ : E Polynomial.X=(Polynomial.X : K[X])^2 := Polynomial.eval_X
    have h₂ : q Polynomial.X=(Polynomial.X : K[X])^2 :=
      Polynomial.eval₂_X (Polynomial.C : K→+*K[X]) _
    exact (congrArg (fun z : (K[X])[X] => E z) h₀).trans (h₁.trans h₂.symm)

theorem eulerSquareGraphEval_kernel :
    RingHom.ker (eulerSquareGraphEval K)=
      Ideal.span (Set.singleton (Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2))) :=
  Polynomial.ker_evalRingHom ((Polynomial.X : K[X])^2)

end EPIPaperI.CobleSecondBlowupChart
