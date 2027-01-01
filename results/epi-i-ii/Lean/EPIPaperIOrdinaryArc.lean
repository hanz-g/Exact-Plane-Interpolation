import EPIPaperIOrdinaryParameter

/-! Realize an integral arc at each point of the unramified open, using the moving value of the slow equation as parameter. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]


open BiranII
variable {H : Type*} [AddCommGroup H] [Module K H]
  {J : Type*} [AddCommGroup J] [Module K J] {k e a : ℕ}


open PowerSeries

open MvPolynomial EPI.Incidence.Coble
variable {f s g : Forms K}
    {ρ : Coord f →ₐ[K] PowerSeries K} {Q : Fin 2 → K}


open EPI.Incidence EPI.Incidence.Marked EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.MarkedMeet EPI.Incidence.Coble.FastSmooth
open EPIOneMarkedRees EPI.PolynomialJet
variable {v : Ten → K × K} {P : Fin 2 → K}

open scoped TensorProduct

theorem integral_slow_parameter [IsAlgClosed K] (pf : Prime f)
    (outside : ∀ i, Q ≠ markCoordinate (v i)) (h : eval Q f = 0)
    (e : eval Q (jac f s) ≠ 0) :
    ∃ ρ : Coord f →ₐ[K] PowerSeries K, AtPoint ρ Q ∧
      ρ (res f s) = PowerSeries.X + PowerSeries.C (eval Q s) ∧
      IntegralArc (tangentMap f) ρ := by
  have d : res f (jac f s) ≠ 0 := by
    intro z
    obtain ⟨w,r⟩ := res_zero.mp z
    exact e (by rw [r,map_mul,h,zero_mul])
  obtain ⟨ρ,u,l,i⟩ := parameterized_branch (S:=K) pf (moved_cross outside h e)
    PowerSeries.constantCoeff_X PowerSeries.X_ne_zero
  have inj : Function.Injective ρ := by
    intro x y m
    have z : (1:K) ⊗ₜ[K] x = (1:K) ⊗ₜ[K] y := by
      apply i
      rw [LinearMap.liftBaseChange_tmul,LinearMap.liftBaseChange_tmul,
        one_smul,one_smul,AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,m]
    simpa using congrArg (TensorProduct.lid K (Coord f)) z
  have k : ρ (res f (MvPolynomial.C (eval Q s))) = PowerSeries.C (eval Q s) :=
    (ρ.comp (res f)).commutes _
  rw [map_sub,map_sub,k,sub_eq_iff_eq_add] at l
  refine ⟨ρ,u,l,integral_arc (s:=s) inj (fun b => d (inj (b.trans (map_zero _).symm))) ?_⟩
  rw [l,map_add,PowerSeries.derivative_X,PowerSeries.derivative_C,add_zero]

end
end EPI.MovingZero
