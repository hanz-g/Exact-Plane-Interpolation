import BiranIIReesChart

/-! A physical distinguished neighbourhood in a Rees chart: we remove
    the other centres by inverting the separating coordinate s. -/
namespace BiranII
noncomputable section
variable {A L : Type*} [CommRing A] [Field L] [Algebra A L]
  (I : Ideal A) (f s : A)

def localRees (L : Type*) [Field L] [Algebra A L] : Subalgebra A L :=
  Algebra.adjoin A (↑(reesChart I f L) ∪ {(algebraMap A L s)⁻¹})

theorem clear_local_rees {z : L} (hs : algebraMap A L s ≠ 0) :
    z ∈ localRees I f s L ↔ ∃ r : ℕ, z * (algebraMap A L s)^r ∈ reesChart I f L := by
  constructor
  · unfold localRees
    intro h
    induction h using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with hz|hz
      · exact ⟨0,by rw [pow_zero,mul_one];exact hz⟩
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact ⟨1,by rw [pow_one,inv_mul_cancel₀ hs];exact one_mem _⟩
    | algebraMap a => exact ⟨0,by rw [pow_zero,mul_one];exact Subalgebra.algebraMap_mem _ _⟩
    | add z w _ _ hz hw =>
      obtain ⟨i,hi⟩ := hz
      obtain ⟨j,hj⟩ := hw
      refine ⟨i+j,?_⟩
      rw [add_mul,pow_add,← mul_assoc,mul_comm ((algebraMap A L s)^i) ((algebraMap A L s)^j),← mul_assoc]
      exact add_mem (mul_mem hi (pow_mem (Subalgebra.algebraMap_mem _ s) _))
        (mul_mem hj (pow_mem (Subalgebra.algebraMap_mem _ s) _))
    | mul z w _ _ hz hw =>
      obtain ⟨i,hi⟩ := hz
      obtain ⟨j,hj⟩ := hw
      refine ⟨i+j,?_⟩
      rw [pow_add,mul_mul_mul_comm]
      exact mul_mem hi hj
  · rintro ⟨i,hi⟩
    have h : (algebraMap A L s)⁻¹ ∈ localRees I f s L := Algebra.subset_adjoin (.inr rfl)
    have g : z * (algebraMap A L s)^i ∈ localRees I f s L := Algebra.subset_adjoin (.inl hi)
    have e := mul_mem g (pow_mem h i)
    rwa [mul_assoc,← mul_pow,mul_inv_cancel₀ hs,one_pow,mul_one] at e

end
end BiranII
