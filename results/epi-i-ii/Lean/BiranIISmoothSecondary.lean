import BiranIISmoothGluing
import BiranIISecondary

/-! Nonzero maximal ideals are detected on another chart by any
    one nonzero function vanishing at the point. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} {B L ι : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [Field L] [Algebra A L] [Algebra B L]
  [IsFractionRing A L]

theorem transfer_nonzero [IsFractionRing B L] (p : A →ₐ[K] K) (q : B →ₐ[K] K)
    (h : samePlace p q L) (a : A) (ha : a ∈ atPoint p) (hne : a ≠ 0) : atPoint q ≠ ⊥ := by
  obtain ⟨c,b,hb,hc,hf⟩ := h a
  rw [mem_atPoint] at ha
  rw [ha,zero_mul] at hc
  intro h0
  have hm : c ∈ atPoint q := hc
  rw [h0,Submodule.mem_bot] at hm
  rw [hm,map_zero] at hf
  have hn : algebraMap B L b ≠ 0 := fun hz =>
    hb (by rw [IsFractionRing.to_map_eq_zero_iff.mp hz,map_zero])
  exact hne (IsFractionRing.to_map_eq_zero_iff.mp ((mul_eq_zero.mp hf).resolve_right hn))

theorem smooth_secondary [CharZero K] [IsDomain A] [IsDomain B]
    [IsNoetherianRing B] [IsIntegrallyClosed B] [IsFractionRing B L]
    [Algebra K L] [IsScalarTower K B L] (x : ι → A →ₐ[K] K) (n : ι → ℕ)
    (v : L) (sep : ∀ d, (∀ z : A →ₐ[K] K, z d = 0) → d = 0)
    (sm : smoothLift K A) (dim : ∀ z : A →ₐ[K] K, dimensionTwo z) :
    secondary x n B v ≤ chartSections K B v := by
  apply revised_descent (fun z : occurrences x B L => z.val.2) v (fun z => n z.val.1)
  intro z
  obtain ⟨a,ha,hne,_⟩ := smooth_parameter (x z.val.1) sep sm dim
  exact transfer_nonzero _ _ z.property.1 a ha hne

end
end BiranII
