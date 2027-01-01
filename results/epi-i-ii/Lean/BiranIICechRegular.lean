import BiranIICechFaces

/-! The pair and triple regularity constraints are respected by the
    first two coboundary maps. -/
namespace BiranII
noncomputable section
variable {K L ρ : Type*} [Field K] [Field L] [Algebra K L]
    (R : ρ → CoefficientChart K L) (S : ρ → Set (Submodule K L))

def singlesSpace : Submodule K (ρ → L) :=
  Submodule.pi Set.univ (localSection R)

theorem delta_zero_into (h : validPlaces R S) (e : framesCompatible R S) :
    (singlesSpace R).map (deltaZero K L ρ) ≤ facesSpace R S := by
  rintro f ⟨z,hz,rfl⟩
  rw [mem_faces]
  intro i j
  change z ∈ singlesSpace R at hz
  rw [singlesSpace,Submodule.mem_pi] at hz
  exact sub_mem (pair_right R S h e i j (hz j (Set.mem_univ _)))
    (pair_left R S h i j (hz i (Set.mem_univ _)))

theorem delta_one_into (h : validPlaces R S) (e : framesCompatible R S) :
    (facesSpace R S).map (deltaOne K L ρ) ≤ triplesSpace R S := by
  rintro f ⟨z,hz,rfl⟩
  rw [mem_triples]
  change z ∈ facesSpace R S at hz
  rw [mem_faces] at hz
  intro i j k M hm
  change (z j k - z i k + z i j) * (R i).frame ∈ M
  rw [add_mul,sub_mul]
  have gjk := (mem_pair R S j k _).mp (hz j k) M ⟨hm.1.2,hm.2⟩
  have gik := (mem_pair R S i k _).mp (hz i k) M ⟨hm.1.1,hm.2⟩
  have gij := (mem_pair R S i j _).mp (hz i j) M hm.1
  exact add_mem (sub_mem (frame_transfers R S e h _ _ M hm.1.2 hm.1.1 _ gjk) gik) gij

theorem delta_zero_cycles :
    (singlesSpace R).map (deltaZero K L ρ) ≤ LinearMap.ker (deltaOne K L ρ) := by
  rintro f ⟨z,_,rfl⟩
  rw [LinearMap.mem_ker]
  funext i j k
  change (z k - z j) - (z k - z i) + (z j - z i) = 0
  ring

end
end BiranII
