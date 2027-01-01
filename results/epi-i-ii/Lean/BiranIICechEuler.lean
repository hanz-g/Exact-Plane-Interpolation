import BiranIICechAgreement

/-! The Euler characteristic of the explicit surface Čech complex
    is the index needed by finite gluing when its H² vanishes. -/
namespace BiranII
open Module
noncomputable section
variable {K L ρ : Type*} [Field K] [Field L] [Algebra K L]
  (R : ρ → CoefficientChart K L) (S : ρ → Set (Submodule K L))

def cechEuler : ℤ := (finrank K (cyclesZero R) : ℤ) -
  finrank K (cechHOne R S) + finrank K (cechHTwo R S)

theorem cech_index [Nonempty ρ] (h : Subsingleton (cechHTwo R S)) :
    cechEuler R S = (finrank K (cechZero R) : ℤ) - finrank K (cechHOne R S) := by
  obtain ⟨f⟩ := cech_zero_agrees R
  have hz : finrank K (cechHTwo R S) = 0 := Module.finrank_zero_of_subsingleton
  rw [cechEuler,f.finrank_eq,hz,Nat.cast_zero,add_zero]

end
end BiranII
