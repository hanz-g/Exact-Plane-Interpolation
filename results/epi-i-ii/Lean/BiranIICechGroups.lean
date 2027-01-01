import BiranIICechRegular

/-! Low-degree Čech groups in the common rational trivialization. -/
namespace BiranII
noncomputable section
variable {K L ρ : Type*} [Field K] [Field L] [Algebra K L]
  (R : ρ → CoefficientChart K L) (S : ρ → Set (Submodule K L))

def deltaTwo (K L ρ : Type*) [Field K] [Field L] [Algebra K L] :
    CechTriples L ρ →ₗ[K] (ρ → ρ → ρ → ρ → L) where
  toFun g i j k t := g j k t - g i k t + g i j t - g i j k
  map_add' := by
    intro z w
    ext i j k t
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro c z
    ext i j k t
    simp [smul_sub,smul_add]

theorem delta_one_cycles :
    (facesSpace R S).map (deltaOne K L ρ) ≤ LinearMap.ker (deltaTwo K L ρ) := by
  rintro f ⟨z,_,rfl⟩
  rw [LinearMap.mem_ker]
  funext i j k t
  change (z k t - z j t + z j k) - (z k t - z i t + z i k) +
    (z j t - z i t + z i j) - (z j k - z i k + z i j) = 0
  ring

def cyclesOne := facesSpace R S ⊓ LinearMap.ker (deltaOne K L ρ)
def cyclesTwo := triplesSpace R S ⊓ LinearMap.ker (deltaTwo K L ρ)

theorem into_cycles_one (h : validPlaces R S) (e : framesCompatible R S) :
    (singlesSpace R).map (deltaZero K L ρ) ≤ cyclesOne R S :=
  le_inf (delta_zero_into R S h e) (delta_zero_cycles R)

theorem into_cycles_two (h : validPlaces R S) (e : framesCompatible R S) :
    (facesSpace R S).map (deltaOne K L ρ) ≤ cyclesTwo R S :=
  le_inf (delta_one_into R S h e) (delta_one_cycles R S)

abbrev cechHOne :=
  ↥(cyclesOne R S) ⧸ (((singlesSpace R).map (deltaZero K L ρ)).comap (cyclesOne R S).subtype)

abbrev cechHTwo :=
  ↥(cyclesTwo R S) ⧸ (((facesSpace R S).map (deltaOne K L ρ)).comap (cyclesTwo R S).subtype)

end
end BiranII
