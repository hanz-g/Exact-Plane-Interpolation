import EPIPaperIMarkedSmoothSingle

/-! The determinantal jump test is a primitive kernel test for every local matrix with nullity at most one on the closed fiber. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
variable {K P Q : Type*} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

attribute [local instance] RingHom.ker_isPrime

open Matrix
variable [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {A : Matrix κ ι P} {ρ : P →+* K}

def PrimitiveVector (ρ : P →+* K) (A : Matrix κ ι P) : Prop :=
  ∃ z, ρ ∘ z ≠ 0 ∧ A *ᵥ z = 0

variable {i : ι}

theorem residual_column (s : Function.Surjective ρ)
    (u : ∀ x, ρ x ≠ 0 → IsUnit x) (h : Pivot (A.map ρ) i) :
    ∃ z, z i = 1 ∧ maximal A = Ideal.span (Set.range (A *ᵥ z)) := by
  obtain ⟨B,r⟩ := retract s u h
  obtain ⟨z,c,v⟩ := r.column
  refine ⟨z,c,le_antisymm (maximal_le A z i (by rw [c];exact isUnit_one)
    (fun j => Ideal.subset_span ⟨j,rfl⟩)) (Ideal.span_le.mpr ?_)⟩
  rintro _ ⟨j,rfl⟩
  exact r.entries v j

theorem minor_test (s : Function.Surjective ρ) (u : ∀ x, ρ x ≠ 0 → IsUnit x)
    (h : Pivot (A.map ρ) i) : maximal A = ⊥ ↔ PrimitiveVector ρ A := by
  constructor
  · intro q
    obtain ⟨z,c,r⟩ := residual_column s u h
    rw [r,Ideal.span_eq_bot] at q
    refine ⟨z,fun m => one_ne_zero (α:=K) ?_,funext fun j => q _ ⟨j,rfl⟩⟩
    exact (map_one ρ).symm.trans ((congrArg ρ c).symm.trans (congrFun m i))
  rintro ⟨z,c,r⟩
  obtain ⟨j,p⟩ := Function.ne_iff.mp c
  exact eq_bot_iff.mpr (maximal_le A z j (u _ p) (fun x => by rw [r];exact Ideal.zero_mem _))

end
end EPI.Incidence.Coble.MarkedSmooth
