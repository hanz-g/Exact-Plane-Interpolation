import EPIRegularDeterminant
/-! A witnessed kernel bound persists on a principal open. No finite basis of the target is needed. -/
namespace EPI.VaryingRows
noncomputable section
set_option autoImplicit false
open Module LinearMap MvPolynomial
universe u v w z
variable {K : Type u} [Field K] {ι : Type v}
variable {V : Type w} [AddCommGroup V] [Module K V] {W : Type z} [AddCommGroup W] [Module K W]

variable [FiniteDimensional K V]

theorem kernel_open (A : (ι → K) → V →ₗ[K] W)
    (h : ∀ v, Regular fun z => A z v) (x : ι → K) :
    ∃ p : MvPolynomial ι K, eval x p = 1 ∧
      ∀ z, eval z p ≠ 0 → finrank K (ker (A z)) ≤ finrank K (ker (A x)) := by
  obtain ⟨S,g⟩ := (ker (A x)).exists_isCompl
  let B (z : ι → K) := (A z).domRestrict S
  have j : Function.Injective (B x) := LinearMap.injective_domRestrict_iff.mpr g.symm.disjoint
  obtain ⟨L,l⟩ := (B x).exists_leftInverse_of_injective (ker_eq_bot.mpr j)
  obtain ⟨p,t,u⟩ := injective_open (fun z => L.comp (B z)) (fun v => (h v.val).linear L) x l
  refine ⟨p,t,fun z hz => ?_⟩
  have m : Function.Injective (B z) :=
    fun _ _ e => u z hz (congrArg L e)
  have k : finrank K S ≤ finrank K (range (A z)) := by
    rw [← finrank_range_of_inj m]
    apply Submodule.finrank_mono
    rintro _ ⟨v,rfl⟩
    exact ⟨v.val,rfl⟩
  have e := Submodule.finrank_add_eq_of_isCompl g
  have r := (A z).finrank_range_add_finrank_ker
  omega

theorem least_open (A : (ι → K) → V →ₗ[K] W)
    (h : ∀ v, Regular fun z => A z v) :
    ∃ p : MvPolynomial ι K, p ≠ 0 ∧
      ∀ z, eval z p ≠ 0 → ∀ x, finrank K (ker (A z)) ≤ finrank K (ker (A x)) := by
  classical
  have b : ∃ n : ℕ, ∃ x : ι → K, finrank K (ker (A x)) = n := ⟨_,0,rfl⟩
  obtain ⟨x,r⟩ := Nat.find_spec b
  have u (y : ι → K) : finrank K (ker (A x)) ≤ finrank K (ker (A y)) :=
    r.le.trans (Nat.find_min' b ⟨y,rfl⟩)
  obtain ⟨p,t,g⟩ := kernel_open A h x
  refine ⟨p,fun hp => ?_,fun z hz y => le_trans (g z hz) (u y)⟩
  simp [hp] at t

end
end EPI.VaryingRows
