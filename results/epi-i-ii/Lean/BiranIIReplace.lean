import BiranIIInterpolation

/-! Actual plane counts for the outer system with old marks and a new
    centre, turning the two numerical inputs into the hypotheses of the
    finite gluing theorem. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K α ι : Type*} [Field K] [Fintype α] [Fintype ι] {k : ℕ}

def centerExact (m : α → ℕ) (r : α → K × K) (z : K × K) (d j : ℕ) : Prop :=
  planeExact (Sum.elim m (fun _ : Unit => j)) (Sum.elim r (fun _ => z)) d

theorem center_count (m : α → ℕ) (r : α → K × K) (z : K × K) (d j : ℕ)
    (h : centerExact m r z d j) :
    (finrank K (ker ((truncatedJet z j d).comp (ker (atSites m r d)).subtype)) : ℤ) =
    max ((tri d : ℤ) - jetLength m - tri j) 0 := by
  have u : jetLength (fun _ : Unit => j) = tri j := by simp [jetLength]
  have v : ker ((atSites (fun _ : Unit => j) (fun _ => z) d).comp
      (ker (atSites m r d)).subtype) =
      ker ((truncatedJet z j d).comp (ker (atSites m r d)).subtype) := by
    ext x
    rw [mem_ker,mem_ker,funext_iff]
    exact ⟨fun a => a (),fun a _ => a⟩
  unfold centerExact planeExact at h
  rw [length_union,u,union_dim,v] at h
  omega

theorem fixed_marks [CharZero K] (m : α → ℕ) (r : α → K × K) (z : K × K)
    (n : ι → ℕ) (p : ι → K × K) (d : ℕ) (hp : Function.Injective p)
    (hc : critical (jetLength n) k)
    (hi : planeDim n p k = 0) (hb : planeExact n p (k+1))
    (ho : centerExact m r z d k) (ho' : tri k < jetLength n → centerExact m r z d (k+1)) :
    ∃ P : MvPolynomial (ι × Bool) K,
      (∃ q, Function.Injective q ∧ MvPolynomial.eval (components q) P = 1) ∧
      ∀ q, MvPolynomial.eval (components q) P ≠ 0 →
        planeExact (Sum.elim m n) (Sum.elim r q) d := by
  have hχ : (tri d : ℤ) - jetLength m ≤ (finrank K (ker (atSites m r d)) : ℤ) := by
    have h := space_lower m r d
    unfold planeDim at h
    omega
  obtain ⟨P,hP,h⟩ := arbitrary_center (ker (atSites m r d)).subtype z n p hp hχ hc
    ((space_empty n p k).mp hi) (space_onto n p (k+1) hc.2.le hb)
    (center_count m r z d k ho) (fun a => center_count m r z d (k+1) (ho' a))
  refine ⟨P,hP,?_⟩
  intro q hq
  unfold planeExact
  rw [union_dim,length_union]
  have eq := h q hq
  omega

end
end BiranII
