import BiranIIGenerators
import BiranIILocalRees
import BiranIIPullback

/-! A single power of the distinguishing coordinate suffices to
    clear every twisted condition after forgetting the twist. -/
namespace BiranII
noncomputable section
variable {A L : Type*} [CommRing A] [Field L] [Algebra A L]
  (I : Ideal A) (s : A) (n : ℕ) (z : L)

def localTwist : Prop :=
  ∀ f ∈ I, f ≠ 0 → z / (algebraMap A L f)^n ∈ localRees I f s L

variable [IsFractionRing A L]

theorem local_down (hs : s ≠ 0) (h : localTwist I s n z)
    (S : Finset A) (e : Ideal.span (S : Set A) ≤ I) :
    ∃ r : ℕ, onGenerators I (z * (algebraMap A L s)^r) S := by
  classical
  have ne : algebraMap A L s ≠ 0 := fun he => hs (IsFractionRing.to_map_eq_zero_iff.mp he)
  induction S using Finset.induction_on with
  | empty => exact ⟨0,fun _ hf => (Finset.notMem_empty _ hf).elim⟩
  | @insert a S _ ih =>
    rw [Finset.coe_insert,Ideal.span_insert] at e
    obtain ⟨e₁,e₂⟩ := sup_le_iff.mp e
    obtain ⟨r,hr⟩ := ih e₂
    by_cases h₀ : a = 0
    · exact ⟨r,fun f hf hn => hr f ((Finset.mem_insert.mp hf).resolve_left (fun h' => hn (h'.trans h₀))) hn⟩
    have hf : algebraMap A L a ≠ 0 := fun he => h₀ (IsFractionRing.to_map_eq_zero_iff.mp he)
    obtain ⟨q,hq⟩ := (clear_local_rees I a s ne).mp (h a (e₁ (Ideal.subset_span (Set.mem_singleton a))) h₀)
    have g := mul_mem hq (pow_mem ((reesChart I a L).algebraMap_mem a) n)
    rw [mul_right_comm,div_mul_cancel₀ _ (pow_ne_zero n hf)] at g
    refine ⟨r+q,fun f he he' => ?_⟩
    rcases Finset.mem_insert.mp he with rfl|he
    · rw [Nat.add_comm,pow_add,← mul_assoc]
      exact mul_mem g (pow_mem ((reesChart I _ L).algebraMap_mem s) r)
    · rw [pow_add,← mul_assoc]
      exact mul_mem (hr f he he') (pow_mem ((reesChart I f L).algebraMap_mem s) q)

theorem local_descend [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (hi : I ≠ ⊥) (hs : s ≠ 0) (h : localTwist I s n z) :
    ∃ r : ℕ, ∃ a : A, z * (algebraMap A L s)^r = algebraMap A L a := by
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian I
  change Ideal.span (S : Set A) = I at hS
  obtain ⟨r,g⟩ := local_down I s n z hs h S hS.le
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (integral_generators I _ hi S hS g)
  exact ⟨r,a,ha.symm⟩

end
end BiranII
