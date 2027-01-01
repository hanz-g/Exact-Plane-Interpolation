import EPIPaperIAlgebraicGermInfinitesimal

/-! The very same local parameters solve the system, and the solution on the formal disk is unique. -/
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

variable {ρ : RingAt F x →+* K} {σ : Local ρ →+* PowerSeries K}

theorem Parametrized.disk (h : Parametrized F x y ρ σ) :
    Expansion σ (germ ρ (baseVar K ι)) := by
  refine ⟨?_,h.parameter,(h.expansion _).trans (put_base ..),fun c =>
    ⟨germ ρ (MvPolynomial.C c),(h.expansion _).trans (put_c ..)⟩⟩
  intro a c
  have u : Function.Surjective ρ := by
    intro s
    obtain ⟨i,rfl⟩ := center_onto x s
    exact ⟨_,h.point i⟩
  apply MarkedSmooth.unit ρ _ u
  rw [← h.residue]
  exact isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp c)

theorem Parametrized.on_inputs (h : Parametrized F x y ρ σ) :
    σ ∘ (germ ρ ∘ unknown K) = y :=
  funext fun i => (h.expansion _).trans (put_var _ _ _ i)

theorem Parametrized.run_zero {δ : Type} {G : δ → Expression ι}
    (h : Parametrized F x y ρ σ) (t : run G X y = 0) :
    run G (germ ρ (baseVar K ι)) (germ ρ ∘ unknown K) = 0 := by
  funext i
  apply h.injective
  rw [Pi.zero_apply,map_zero,run,Implicit.evaluate_map,h.disk.image,h.on_inputs]
  exact congrFun t i

theorem lift_unique [Fintype ι] [Fintype κ] [PerfectField K]
    (h : Function.Bijective (differential F x)) :
    ∃! z : ι → PowerSeries K, constantCoeff ∘ z = x ∧ run F X z = C ∘ run F 0 x ∧
      ∃ r s, Parametrized F x z r s := by
  have a : (constantCoeff : PowerSeries K →+* K) ∘ (C ∘ run F 0 x) = run F 0 x :=
    funext fun _ => constantCoeff_C _
  obtain ⟨z,t,v⟩ := Implicit.prescribe F x h.2 a
  refine ⟨z,⟨v,t,parametrize h t v⟩,?_⟩
  rintro w ⟨c,r,_⟩
  exact series_unique h.1 v c (r.trans t.symm)

end
end EPI.Incidence.Coble.AlgebraicGerm
