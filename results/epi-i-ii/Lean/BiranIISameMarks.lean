import BiranIICommonPlane
import BiranIITransport

/-! A single marked plane works for every compact subregion of
every cone on the fixed index set. The marked plane itself does not
depend on the inputs of the transport theorem. -/
namespace BiranII
noncomputable section
variable {K ι α : Type*} [Field K] [CharZero K] [Fintype ι] [Fintype α]

def exactAtMarks (p : ι → K × K) (S : Set (ι → ℝ)) (M : ℝ) : Prop :=
  ∀ n : ι → ℕ, (∀ i, 0 < n i) → M ≤ radius (realOrders n) →
    unitOrder (realOrders n) ∈ S → ∀ D : ℕ, planeExact n p (D+1)

def markedCone (p : ι → K × K) (X : Set (ι → ℝ)) : Prop :=
  sphereOpen X ∧ ∀ S, IsCompact S → S ⊆ X → ∃ M, exactAtMarks p S M

theorem marked_generic {p : ι → K × K} {X : Set (ι → ℝ)}
    (h : markedCone p X) : asymptoticCone K X := by
  refine ⟨h.1,fun S hs hi => ?_⟩
  obtain ⟨M,hm⟩ := h.2 S hs hi
  exact ⟨M,fun n hn hr hu D => generic_of_one n p _ (hm n hn hr hu D)⟩

theorem common_plane [Uncountable K] :
    ∃ p : ι → K × K, Function.Injective p ∧
      (∀ S M, exactThroughout K S M ↔ exactAtMarks p S M) ∧
      ∀ X, asymptoticCone K X ↔ markedCone p X := by
  obtain ⟨p,hp,he⟩ := all_generic (ι := ι) (K := K)
  have e (S : Set (ι → ℝ)) (M : ℝ) : exactThroughout K S M ↔ exactAtMarks p S M :=
    ⟨fun h n hn hr hu D => he n _ (h n hn hr hu D),
     fun h n hn hr hu D => generic_of_one n p _ (h n hn hr hu D)⟩
  refine ⟨p,hp,e,fun X => ⟨fun h => ?_,marked_generic⟩⟩
  refine ⟨h.1,fun S hs hi => ?_⟩
  obtain ⟨M,hm⟩ := h.2 S hs hi
  exact ⟨M,(e S M).mp hm⟩

theorem transport_same_marks [Uncountable K] [Nonempty ι] :
    ∃ p : α ⊕ ι → K × K, Function.Injective p ∧
      ∀ (X : Set (α ⊕ Unit → ℝ)) (Y : Set (ι → ℝ)),
      asymptoticCone K X → asymptoticCone K Y → markedCone p (gluedCone X Y) := by
  obtain ⟨p,hp,_,h⟩ := common_plane (ι := α ⊕ ι) (K := K)
  exact ⟨p,hp,fun _ _ a b => (h _).mp (transport a b)⟩

end
end BiranII
