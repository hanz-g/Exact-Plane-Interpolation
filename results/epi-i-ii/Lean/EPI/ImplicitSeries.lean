import EPI.ImplicitIterate

/-! An implicit function theorem for any polynomial system with surjective linearization in the unknowns. It allows prescribed output series and an explicit parameter. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]
variable {n : ℕ} {u v : ι → K}

variable {F : κ → Expression ι}

open PowerSeries
variable {x y : ι → PowerSeries K} {w : κ → PowerSeries K}

variable {r : ℕ}

theorem prescribe (F : κ → Expression ι) (u : ι → K)
    (t : Function.Surjective (differential F u)) (b : constantCoeff ∘ w = run F 0 u) :
    ∃ y, run F X y = w ∧ constantCoeff ∘ y = u := by
  have z : constantCoeff ∘ (C ∘ u) = u := funext fun i => constantCoeff_C (u i)
  have a : Approx F u w 1 (C ∘ u) := by
    refine ⟨z,?_⟩
    rw [pow_one]
    apply (residue K).zero
    have l := run_map constantCoeff F X (C ∘ u)
    rw [constantCoeff_X,z,← b] at l
    funext i
    rw [Function.comp_apply,Pi.sub_apply,map_sub,Pi.zero_apply,sub_eq_zero]
    exact congrFun l i
  obtain ⟨y,s,_,d⟩ := lift t (by decide) a
  exact ⟨y,s,d⟩

def SmoothAt (F : κ → Expression ι) (u : ι → K) :=
  run F 0 u = 0 ∧ Function.Surjective (differential F u)

theorem SmoothAt.solve (h : SmoothAt F u) :
    ∃ y : ι → PowerSeries K, run F X y = 0 ∧ constantCoeff ∘ y = u :=
  prescribe F u h.2 (by rw [h.1];ext;simp)

theorem solve (a : run F 0 u = 0)
    (b : ∀ t : κ → K, ∃ v, run F 0 (vary u v) = eps ∘ t) :
    ∃ y : ι → PowerSeries K, run F X y = 0 ∧ constantCoeff ∘ y = u :=
  SmoothAt.solve ⟨a,(onto_iff a).mpr b⟩

end
end EPI.Incidence.Implicit
