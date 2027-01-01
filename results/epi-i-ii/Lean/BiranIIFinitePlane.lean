import BiranIIReplace
import BiranIIDistinct

/-! The finite single-centre replacement rule for actual plane systems.
    Degree D is represented by the strict upper bound D+1. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K α ι : Type*} [Field K] [Fintype α] [Fintype ι] {k d : ℕ}

def genericExact (K : Type*) [Field K] (n : ι → ℕ) (d : ℕ) : Prop :=
  principalGood (fun p : ι → K × K => Function.Injective p ∧ planeExact n p d)

theorem generic_witness {n : ι → ℕ} {d : ℕ} (h : genericExact K n d) :
    ∃ p : ι → K × K, Function.Injective p ∧ planeExact n p d := by
  obtain ⟨P,⟨p,hp⟩,e⟩ := h
  exact ⟨p,e p hp⟩

variable [CharZero K]

theorem generic_of_one (n : ι → ℕ) (p : ι → K × K) (d : ℕ)
    (h : planeExact n p d) : genericExact K n d := by
  obtain ⟨P,e,f⟩ := principal_kernel (fun q => atSites n q d) (regular_site n) p
  apply general_distinct
  refine ⟨P,⟨p,by rw [e];exact one_ne_zero⟩,?_⟩
  intro q hq
  have hs : planeDim n q d ≤ planeDim n p d := f q hq
  exact le_antisymm (hs.trans h.le) (space_lower n q d)

theorem generic_iff_one (n : ι → ℕ) (d : ℕ) :
    genericExact K n d ↔ ∃ p : ι → K × K, planeExact n p d :=
  ⟨fun h => by obtain ⟨p,_,e⟩ := generic_witness h; exact ⟨p,e⟩,
   fun ⟨p,e⟩ => generic_of_one n p d e⟩

theorem finite_replacement (m : α → ℕ) (r : α → K × K) (z : K × K)
    (n : ι → ℕ) (p : ι → K × K) (D : ℕ) (hp : Function.Injective p)
    (hc : critical (jetLength n) k)
    (hi : planeDim n p k = 0) (hb : planeExact n p (k+1))
    (ho : centerExact m r z (D+1) k)
    (ho' : tri k < jetLength n → centerExact m r z (D+1) (k+1)) :
    genericExact K (Sum.elim m n) (D+1) := by
  obtain ⟨P,⟨q,_,e⟩,h⟩ := fixed_marks m r z n p (D+1) hp hc hi hb ho ho'
  exact generic_of_one _ (Sum.elim r q) _ (h q (by rw [e];exact one_ne_zero))

theorem joint_witness {n l : ι → ℕ} {d e : ℕ} (h : genericExact K n d)
    (g : genericExact K l e) :
    ∃ p : ι → K × K, Function.Injective p ∧ planeExact n p d ∧ planeExact l p e := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨P,⟨p,hp⟩,f⟩ := common_open h g
  obtain ⟨⟨i,x⟩,_,y⟩ := f p hp
  exact ⟨p,i,x,y⟩

theorem generic_replacement (m : α → ℕ) (n : ι → ℕ) (D : ℕ)
    (hc : critical (jetLength n) k)
    (hi : genericExact K n k) (hb : genericExact K n (k+1))
    (ho : genericExact K (Sum.elim m (fun _ : Unit => k)) (D+1))
    (ho' : tri k < jetLength n →
      genericExact K (Sum.elim m (fun _ : Unit => k+1)) (D+1)) :
    genericExact K (Sum.elim m n) (D+1) := by
  obtain ⟨p,hp,hi',hb'⟩ := joint_witness hi hb
  have empty : planeDim n p k = 0 := hi'.trans (Nat.sub_eq_zero_of_le hc.1)
  have both : ∃ r : α ⊕ Unit → K × K,
      planeExact (Sum.elim m (fun _ : Unit => k)) r (D+1) ∧
      (tri k < jetLength n → planeExact (Sum.elim m (fun _ : Unit => k+1)) r (D+1)) := by
    by_cases a : tri k < jetLength n
    · obtain ⟨r,_,x,y⟩ := joint_witness ho (ho' a)
      exact ⟨r,x,fun _ => y⟩
    · obtain ⟨r,_,x⟩ := generic_witness ho
      exact ⟨r,x,fun ha => (a ha).elim⟩
  obtain ⟨r,x,y⟩ := both
  have g : Sum.elim (r ∘ Sum.inl) (fun _ : Unit => r (.inr ())) = r := by
    funext i
    cases i <;> rfl
  apply finite_replacement m (r ∘ Sum.inl) (r (.inr ())) n p D hp hc empty hb'
  · unfold centerExact
    rw [g]
    exact x
  · unfold centerExact
    rw [g]
    exact y

end
end BiranII
