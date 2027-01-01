import BiranIIUnmodified

namespace BiranII
noncomputable section
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem exact_transport (f : V ≃ₗ[K] W) (t : ℤ) (h : exactSpace K V t) : exactSpace K W t := by
  let _ := h.1
  exact ⟨Module.Finite.equiv f,(congrArg Int.ofNat f.finrank_eq).symm.trans h.2⟩

theorem exact_transport_iff (f : Nonempty (V ≃ₗ[K] W)) (t : ℤ) :
    exactSpace K V t ↔ exactSpace K W t := by
  obtain ⟨f⟩ := f
  exact ⟨exact_transport f t,exact_transport f.symm t⟩

end
end BiranII
