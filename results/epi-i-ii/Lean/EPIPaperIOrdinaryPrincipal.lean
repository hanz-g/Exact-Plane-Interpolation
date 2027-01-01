import EPIPaperIOrdinaryFlow

/-! Simultaneous ordinary jets on a principal open. The proof needs no genus formula and no degree condition on the linear series. -/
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


open PowerSeries

variable {R : Type*} [CommRing R] [Algebra K R]
    {ρ : R →ₐ[K] PowerSeries K} {D : R →ₗ[K] R}

def jetCoefficient (ρ : R →ₐ[K] PowerSeries K) (U : Submodule K R) (j : ℕ) : U →ₗ[K] K :=
  ((coeff j).comp ρ.toLinearMap).domRestrict U

def Ordinary (ρ : R →ₐ[K] PowerSeries K) (U : Submodule K R) : Prop :=
  ∀ x ∈ U, PowerSeries.X ^ finrank K U ∣ ρ x → x = 0

theorem Ordinary.separate {U : Submodule K R} (h : Ordinary ρ U) :
    Separate (jetCoefficient ρ U) := by
  intro v hv
  exact Subtype.ext (h v.val v.property (X_pow_dvd_iff.mpr hv))

theorem ordinary_open [CharZero K] [IsDomain R] (D : R →ₗ[K] R)
    (U : Submodule K R) [FiniteDimensional K U] :
    ∃ b : R, b ≠ 0 ∧ ∀ ρ : R →ₐ[K] PowerSeries K, IntegralArc D ρ →
      constantCoeff (ρ b) ≠ 0 → Ordinary ρ U := by
  suffices h : ∀ n : ℕ, ∀ A : Submodule K R, ∀ [FiniteDimensional K A], finrank K A = n →
      ∃ b : R, b ≠ 0 ∧ ∀ ρ : R →ₐ[K] PowerSeries K, IntegralArc D ρ →
        constantCoeff (ρ b) ≠ 0 → Ordinary ρ A from h _ U rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hA dim
    by_cases w : ∃ s ∈ A, s ≠ 0
    · obtain ⟨s,hs,ne⟩ := w
      have q := image_drop A (shear D s) hs ne (shear_self D s)
      obtain ⟨b,hb,g⟩ := ih _ (q.trans_eq dim) _ rfl
      refine ⟨s*b,mul_ne_zero ne hb,?_⟩
      intro ρ h o x hx r
      rw [map_mul,map_mul,mul_ne_zero_iff] at o
      have z : constantCoeff (ρ x) = 0 := by
        rw [← coeff_zero_eq_constantCoeff]
        exact (X_pow_dvd_iff.mp r) 0 (by omega)
      exact h.zero o.1 z (g ρ h o.2 _ (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
        ((pow_dvd_pow _ (show finrank K (A.map (shear D s)) ≤ finrank K A-1 by omega)).trans
          (h.shear_order r s)))
    exact ⟨1,one_ne_zero,fun _ _ _ x hx _ => Classical.byContradiction fun h => w ⟨x,hx,h⟩⟩

end
end EPI.MovingZero
