import EPIPaperISexticOriginalCobleDVRSecondActualWConormalRatioTransition

/-! Literal arbitrary coefficient lifts do not change an original
native conormal row. A common actual scale on the two native rows
is preserved by any matching pair of reduced coefficients. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
set_option autoImplicit false
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

theorem actual_native_linear_row_conormal_scale
    (s₀ t₀ s₁ t₁ a₀ b₀ a₁ b₁ u : A)
    (hs₀ : s₀∈I) (ht₀ : t₀∈I)
    (hs : s₁-u*s₀∈I^2) (ht : t₁-u*t₀∈I^2)
    (ha : Ideal.Quotient.mk I a₁=Ideal.Quotient.mk I a₀)
    (hb : Ideal.Quotient.mk I b₁=Ideal.Quotient.mk I b₀) :
    (a₁*s₁+b₁*t₁)-u*(a₀*s₀+b₀*t₀)∈I^2 := by
  let q := Ideal.Quotient.mk I
  have hA : a₁-a₀∈I := Ideal.Quotient.eq_zero_iff_mem.mp
    ((map_sub q _ _).trans ((congrArg (fun z => z-q a₀) ha).trans (sub_self _)))
  have hB : b₁-b₀∈I := Ideal.Quotient.eq_zero_iff_mem.mp
    ((map_sub q _ _).trans ((congrArg (fun z => z-q b₀) hb).trans (sub_self _)))
  have hS : (a₁-a₀)*s₀∈I^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hA hs₀
  have hT : (b₁-b₀)*t₀∈I^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hB ht₀
  have he : (a₁*s₁+b₁*t₁)-u*(a₀*s₀+b₀*t₀) =
      (a₁*(s₁-u*s₀)+b₁*(t₁-u*t₀))+u*((a₁-a₀)*s₀+(b₁-b₀)*t₀) := by ring
  rw [he]
  exact (I^2).add_mem ((I^2).add_mem ((I^2).mul_mem_left a₁ hs) ((I^2).mul_mem_left b₁ ht))
    ((I^2).mul_mem_left u ((I^2).add_mem hS hT))

theorem actual_native_linear_row_conormal_same_lifts
    (s t a₀ b₀ a₁ b₁ : A)
    (hs : s∈I) (ht : t∈I)
    (ha : Ideal.Quotient.mk I a₁=Ideal.Quotient.mk I a₀)
    (hb : Ideal.Quotient.mk I b₁=Ideal.Quotient.mk I b₀) :
    (a₁*s+b₁*t)-(a₀*s+b₀*t)∈I^2 := by
  have hz : ∀ z : A,z-1*z∈I^2 := fun z => by rw [one_mul,sub_self];exact (I^2).zero_mem
  simpa only [one_mul] using actual_native_linear_row_conormal_scale I s t s t a₀ b₀ a₁ b₁ 1 hs ht (hz s) (hz t) ha hb

end EPIPaperI.CobleSecondBlowupChart
