import EPIPaperIEulerProfile

/-! The exact sequence of the union controls both the Euler characteristic and the higher cohomology. -/
namespace EPI.Incidence.Coble.CurveEuler
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}}
open EPI.Incidence.Coble.TwoBranches
open Scheme.Modules

open CategoryTheory CategoryTheory.Limits
variable [X.Over (Spec (.of K))]
variable {M N : X.Modules} {a b c : ℤ} {d : ℕ}

theorem Value.kernel {S : ShortComplex X.Modules} (h : S.ShortExact)
    (m : Value K S.X₂ (d+1) a) (n : Value K S.X₃ d b) (hd : d ≤ 1) :
    Value K S.X₁ (d+1) (a-b) := by
  have := m.finite
  have := n.finite
  have v (i : ℕ) : Module.Finite K (Cohomology S.X₁ i) := by
    cases i with
    | zero =>
      have := h.mono_f
      exact finite_cohomology_zero_of_mono K S.f
    | succ i => exact finite_cohomology_X₁ K X h i _ rfl
  refine ⟨v,?_,?_⟩
  · rintro (_|i) hi
    · omega
    exact TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_X₁ h i _ rfl
      (n.vanish i (by omega)) (m.vanish _ hi)
  have r : cohomologyδBaseLinear K X h 1 2 rfl = 0 :=
    LinearMap.ext fun x => by rw [(n.vanish 1 hd).elim x 0,map_zero,LinearMap.zero_apply]
  have t := eulerCharBelow_eq_add_of_cohomologyδ_eq_zero K h 1
    (fun i _ _ => v i) (fun i _ => m.finite i) r
  rw [m.euler,n.euler] at t
  exact eq_sub_of_add_eq t.symm

variable {I J : X.IdealSheafData}

theorem join (m : Value K I.pushforwardSubscheme (d+1) a)
    (n : Value K J.pushforwardSubscheme (d+1) b)
    (e : Value K (I ⊔ J).pushforwardSubscheme d c) (hd : d ≤ 1) :
    Value K (I ⊓ J).pushforwardSubscheme (d+1) (a+b-c) :=
  Value.kernel (shortExact_mayerVietoris I J) (m.sum n) e hd

end
end EPI.Incidence.Coble.CurveEuler
