import EPIPaperIOrdinaryPrincipal

/-! Intersect finitely many opens before choosing the point. No restriction on the requested jet orders is required. -/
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

theorem family_open [CharZero K] [IsDomain R] (D : R →ₗ[K] R)
    {ι : Type*} [Fintype ι] (U : ι → Submodule K R) [∀ i, FiniteDimensional K (U i)] :
    ∃ b : R, b ≠ 0 ∧ ∀ ρ : R →ₐ[K] PowerSeries K, IntegralArc D ρ →
      constantCoeff (ρ b) ≠ 0 → ∀ i, Ordinary ρ (U i) := by
  choose b hb ok using fun i => ordinary_open D (U i)
  refine ⟨∏ i, b i,Finset.prod_ne_zero_iff.mpr fun i _ => hb i,?_⟩
  intro ρ h g i
  rw [map_prod,map_prod,Finset.prod_ne_zero_iff] at g
  exact ok i ρ h (g i (Finset.mem_univ _))

def sectionJets (ρ : R →ₐ[K] PowerSeries K) (n : ℕ) :=
  readTo (fun j => (coeff j).comp ρ.toLinearMap) n

theorem Ordinary.all_lengths {U : Submodule K R} [FiniteDimensional K U]
    (h : Ordinary ρ U) (n : ℕ) :
    finrank K (U.map (sectionJets ρ n)) = min (finrank K U) n := by
  rw [← LinearMap.range_domRestrict]
  exact h.separate.rank n

end
end EPI.MovingZero
