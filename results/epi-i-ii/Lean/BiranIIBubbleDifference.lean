import BiranIIMarkedAffine

/-! The obstruction quotient for the two open restrictions,
using the actual twisted Rees charts. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K ι : Type*} [Field K] [CharZero K] (L : Type*) [Field L]
  [Algebra K L] [Algebra (planeRing K) L] [IsScalarTower K (planeRing K) L]
  [IsFractionRing (planeRing K) L] (n : ι → ℕ) (q : ι → K × K) (d : ℕ)

def bubbleDifference : Submodule K (affineFunctions K) :=
  (markedAffine L n q).comap (toPlaneField K L) ⊔
    ((atInfinity K d).map (toPlaneField K L)).comap (toPlaneField K L)

theorem bubble_difference :
    bubbleDifference L n q d = affineFat n q ⊔ atInfinity K d := by
  have h : (markedAffine L n q).comap (toPlaneField K L) = affineFat n q :=
    Submodule.ext (regular_affine L n q)
  rw [bubbleDifference,h,Submodule.comap_map_eq,
    ker_eq_bot.mpr to_field_injective,sup_bot_eq]

theorem difference_image (f : affineFunctions K) :
    f ∈ bubbleDifference L n q d ↔
      ∃ a b : affineFunctions K, toPlaneField K L a ∈ markedAffine L n q ∧
        towardsInfinity K d (toPlaneField K L b) ∧ f = b-a := by
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨-x,y,by rw [map_neg];exact neg_mem hx,(towards_iff d _).mpr hy,
      by rw [sub_neg_eq_add,add_comm]⟩
  rintro ⟨x,y,hx,hy,rfl⟩
  exact sub_mem (Submodule.mem_sup_right ((towards_iff d _).mp hy)) (Submodule.mem_sup_left hx)

abbrev bubbleFirst := affineFunctions K ⧸ bubbleDifference L n q d

theorem bubble_first [Fintype ι] (hq : Function.Injective q) :
    Subsingleton (bubbleFirst L n q d) ↔ Subsingleton (bubbleCokernel n q d) := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  rw [bubbleFirst,bubble_difference]
  exact plane_acyclic_iff n q d hq

theorem bubble_low [Fintype ι] {k : ℕ}
    (hn : ∃ i, 0 < n i) (hc : critical (jetLength n) k)
    (hi : finrank K (bubbleGlobal L n q (k-1)) = 0) : planeDim n q k = 0 := by
  rw [bubble_global,Nat.sub_add_cancel (critical_positive hn hc)] at hi
  exact hi

end
end BiranII
