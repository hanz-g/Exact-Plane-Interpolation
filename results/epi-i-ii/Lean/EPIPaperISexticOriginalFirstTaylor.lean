import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.Ring

/-! Two-coordinate Taylor readback in the same dual-number ring as the
actual original affine image jets. Independent of any Hessian formula. -/
noncomputable section

namespace EPIPaperISexticProj
universe u
variable (K : Type u) [Field K]

def literalPlanePointEval (u v : K) : MvPolynomial (Fin 2) K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (fun i : Fin 2 => if i = 0 then u else v)

def literalPlaneDualEval (u v du dv : K) :
    MvPolynomial (Fin 2) K →+* TrivSqZeroExt K K :=
  MvPolynomial.eval₂Hom (algebraMap K (TrivSqZeroExt K K))
    (fun i : Fin 2 => if i = 0 then (u,du) else (v,dv))

private theorem originalDual_snd_mul (a b : TrivSqZeroExt K K) :
    (a*b).snd = a.fst*b.snd+a.snd*b.fst := rfl

theorem literalPlaneDualEval_snd (p : MvPolynomial (Fin 2) K) (u v du dv : K) :
    (literalPlaneDualEval K u v du dv p).snd =
      literalPlanePointEval K u v (MvPolynomial.pderiv 0 p)*du +
      literalPlanePointEval K u v (MvPolynomial.pderiv 1 p)*dv := by
  let E := literalPlaneDualEval K u v du dv
  let S := literalPlanePointEval K u v
  have hEC (c : K) : E (MvPolynomial.C c) = (c,0) := MvPolynomial.eval₂Hom_C _ _ _
  have hSC (c : K) : S (MvPolynomial.C c) = c := MvPolynomial.eval₂Hom_C _ _ _
  have hE0 : E (MvPolynomial.X 0) = (u,du) := MvPolynomial.eval₂Hom_X' _ _ _
  have hE1 : E (MvPolynomial.X 1) = (v,dv) := MvPolynomial.eval₂Hom_X' _ _ _
  have hS0 : S (MvPolynomial.X 0) = u := MvPolynomial.eval₂Hom_X' _ _ _
  have hS1 : S (MvPolynomial.X 1) = v := MvPolynomial.eval₂Hom_X' _ _ _
  let π := (TrivSqZeroExt.fstHom K K K).toRingHom
  have hf : π.comp E = S := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change (E (MvPolynomial.C c)).fst = S (MvPolynomial.C c)
      exact (congrArg (fun z : TrivSqZeroExt K K => z.fst) (hEC c)).trans (hSC c).symm
    · intro j
      change (E (MvPolynomial.X j)).fst = S (MvPolynomial.X j)
      rcases ((show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) j) with rfl | rfl
      · exact (congrArg (fun z : TrivSqZeroExt K K => z.fst) hE0).trans hS0.symm
      · exact (congrArg (fun z : TrivSqZeroExt K K => z.fst) hE1).trans hS1.symm
  have hfst (q : MvPolynomial (Fin 2) K) : (E q).fst = S q :=
    RingHom.congr_fun hf q
  change (E p).snd = S (MvPolynomial.pderiv 0 p)*du + S (MvPolynomial.pderiv 1 p)*dv
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [hEC]
    simp
  | add a b ha hb =>
    rw [map_add, TrivSqZeroExt.snd_add, ha, hb]
    simp only [map_add]
    ring
  | mul_X q j hq =>
    rw [map_mul, originalDual_snd_mul K, hfst, hq]
    simp only [MvPolynomial.pderiv_mul]
    rcases ((show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) j) with rfl | rfl
    · simp [hE0, hS0, MvPolynomial.pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]; ring
    · simp [hE1, hS1, MvPolynomial.pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)]; ring

end EPIPaperISexticProj
