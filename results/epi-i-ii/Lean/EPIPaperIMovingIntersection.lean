import EPIPaperIMovingQuotient

/-! From the Euler lower bound to equality and the exact intersection dimension. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]


open BiranII
variable {H : Type*} [AddCommGroup H] [Module K H]
  {J : Type*} [AddCommGroup J] [Module K J] {k e a : ℕ}

namespace Motion
variable (F : Motion K W H J k) (p : V →ₗ[K] H)

theorem quotient_dimension (U Y : Submodule K H) [FiniteDimensional K U] :
    finrank K (U.map Y.mkQ) + finrank K (U ⊓ Y : Submodule K H) = finrank K U := by
  have h := (Y.mkQ.domRestrict U).finrank_range_add_finrank_ker
  rw [range_domRestrict,ker_domRestrict,Y.ker_mkQ] at h
  rwa [← (Y.submoduleOfEquivInf U).finrank_eq]

variable [FiniteDimensional K W] [FiniteDimensional K H]

theorem sharp (i : Function.Injective F.bottom) (U : Submodule K H)
    (r : min (finrank K U) e ≤ finrank K (U.map F.low))
    (u : e ≤ finrank K (range F.low)) (l : finrank K H ≤ finrank K W + e) :
    ∀ᶠ t in cofinite, Function.Injective (F.proj t) ∧
      finrank K H = finrank K (range (F.proj t)) + e ∧
      finrank K (U ⊓ range (F.proj t) : Submodule K H) = finrank K U - e := by
  filter_upwards [F.rank_test i U r,F.position ⊤] with t h g
  have a := finrank_range_of_inj h.1
  have b := (range (F.proj t)).finrank_quotient_add_finrank
  have c := quotient_dimension U (range (F.proj t))
  have d := (U.map (range (F.proj t)).mkQ).finrank_le
  rw [Submodule.map_top,Submodule.map_top,ker_eq_bot.mpr i,finrank_bot,add_zero] at g
  have o := (range (range (F.proj t)).mkQ).finrank_le
  have m := h.2
  exact ⟨h.1,by omega,by omega⟩

end Motion

end
end EPI.MovingZero
