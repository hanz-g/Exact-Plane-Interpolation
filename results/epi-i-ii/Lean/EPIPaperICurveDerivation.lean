import EPIPaperITangentChain
import EPI.CobleRestriction

/-! The Hamiltonian derivation on the actual plane curve. No splitting of the quotient map is used. -/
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

theorem keeps (f : Forms K) :
    (ideal f).restrictScalars K ≤ ker ((res f).toLinearMap.comp (jac f)) := by
  intro x hx
  obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp (show x ∈ ideal f from hx)
  apply LinearMap.mem_ker.mpr
  change res f (jac f (f*w)) = 0
  rw [res_zero,jac_apply,pderiv_mul,pderiv_mul]
  use jac f w
  rw [jac_apply]
  ring

def tangentMap (f : Forms K) : Coord f →ₗ[K] Coord f :=
  ((ideal f).restrictScalars K).liftQ ((res f).toLinearMap.comp (jac f)) (keeps f)

theorem tangent_res (f g : Forms K) : tangentMap f (res f g) = res f (jac f g) := rfl

theorem integral_arc (i : Function.Injective ρ) (b : ρ (res f (jac f s)) ≠ 0)
    (v : PowerSeries.derivative (ρ (res f s)) = 1) :
    IntegralArc (tangentMap f) ρ := by
  refine ⟨i,ρ (res f (jac f s)),b,?_⟩
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal f) x
  have z : (ρ.comp (res f)) f = 0 := by
    rw [AlgHom.comp_apply,res_zero.mpr (dvd_refl f),map_zero]
  exact transverse_derivative (f:=f) (s:=s) (ρ.comp (res f)) z v p

end
end EPI.MovingZero
