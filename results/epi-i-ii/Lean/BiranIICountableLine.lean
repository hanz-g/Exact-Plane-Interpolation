import BiranIICountableChart
import BiranIIFinitePlane

/-! Countably many nonempty opens in ordered affine line configurations
    have a common point over any uncountable field. -/
namespace BiranII
open Filter Polynomial
noncomputable section
variable {K ι δ : Type*} [Field K]

def lineEvaluation (K : Type*) [Field K] : K → K[X] →ₐ[K] K := fun t => aeval t

theorem line_avoids [Uncountable K] [Countable δ] :
    avoids (lineEvaluation K) δ := by
  intro P h
  have e (d : δ) : {t : K | ¬ ¬(P d).IsRoot t}.Finite :=
    eventually_cofinite.mp (eventually_cofinite_not_isRoot (h d))
  by_contra! g
  apply Set.not_countable_univ (α := K)
  refine (Set.countable_iUnion fun d => (e d).countable).mono ?_
  intro t _
  obtain ⟨d,hd⟩ := g t
  apply Set.mem_iUnion.mpr
  refine ⟨d,not_not.mpr ?_⟩
  exact hd

theorem line_rename (P : MvPolynomial ι K) (x : ι → K) :
    chartEval (lineEvaluation K) x (MvPolynomial.rename (fun i => (i,X)) P) =
      MvPolynomial.eval x P := by
  let f : MvPolynomial ι K →+* K := (chartEval (lineEvaluation K) x).comp
    (MvPolynomial.rename (fun i => (i,X)) : MvPolynomial ι K →ₐ[K]
      CoordRing K K[X] ι).toRingHom
  have e : f = MvPolynomial.eval x := by
    ext i
    · simp [f,chartEval]
    · simp [f,chart_eval_x,lineEvaluation]
  exact DFunLike.congr_fun e P

end
end BiranII
