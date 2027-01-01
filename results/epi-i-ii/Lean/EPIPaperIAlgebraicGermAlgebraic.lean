import EPIPaperIAlgebraicGermRealization

/-! Algebraic solution of any smooth polynomial system. The original equations hold on a smooth curve germ with uniformizer the original parameter. -/
namespace EPI.Incidence.Coble.AlgebraicGerm
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Implicit
open EPI.Incidence.Coble.MarkedSmooth
open IsLocalRing
universe u
variable {K : Type u} [Field K] {ι κ : Type}
variable {F : κ → Expression ι} {x : ι → K}

open MarkedSlice
attribute [local instance] RingHom.ker_isPrime
variable {A : Type u} [CommRing A]

open PowerSeries
variable {y : ι → PowerSeries K}

structure AlgebraicSolution (F : κ → Expression ι) (x : ι → K) (y : ι → PowerSeries K) : Prop where
  reduction : constantCoeff ∘ y = x
  equations : run F X y = 0
  affine : ∃ (β : Type) (_ : Fintype β) (G : β → Expression ι) (e : κ → β)
      (ρ : RingAt G x →+* K) (σ : Local ρ →+* PowerSeries K),
    (∀ i, G (e i) = F i) ∧ Function.Bijective (differential G x) ∧
    Parametrized G x y ρ σ ∧ Expansion σ (germ ρ (baseVar K ι)) ∧
    run F (germ ρ (baseVar K ι)) (germ ρ ∘ unknown K) = 0

theorem algebraic_solution [Fintype ι] [Fintype κ] [PerfectField K]
    (h : Implicit.SmoothAt F x) :
    ∃ y, AlgebraicSolution F x y := by
  obtain ⟨β,b,G,e,a,r⟩ := square h.2
  obtain ⟨y,⟨c,q,ρ,σ,t⟩,_⟩ := lift_unique r
  have z : run F X y = 0 := by
    funext i
    have j := congrFun q (e i)
    rw [Function.comp_apply,run,run,a] at j
    have l : atValue 0 x (F i) = 0 := congrFun h.1 i
    rw [l,map_zero] at j
    exact j
  exact ⟨y,c,z,β,b,G,e,ρ,σ,a,r,t,t.disk,t.run_zero z⟩

end
end EPI.Incidence.Coble.AlgebraicGerm
