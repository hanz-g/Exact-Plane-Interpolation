import EPIPaperIMovingKernelReadout

/-! Choose the unit, frame and even the sampled source after choosing the direction. Only the pole fibre is fixed -/
namespace EPI.MovingZero.Binary
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap BiranII
open scoped Polynomial
variable {K : Type*} [Field K] {a e k : ℕ}
variable {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
variable {S Z : Submodule K (Binary K)} {B : Submodule K K[X]}
    {r : PowerSeries K} {i : U →ₗ[K] PowerSeries K}


variable {ι : Type*} {V T : ι → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)]
    [∀ x, AddCommGroup (T x)] [∀ x, Module K (T x)]



theorem kernel_fixed_fibre [CharZero K] [FiniteDimensional K B]
    (F : ∀ x : ι, (V x × U) →ₗ[K] T x) (l : finrank K B + finrank K U ≤ a)
    (k : ∀ᶠ y in cofinite, ∃ (r : PowerSeries K) (S : Submodule K (Binary K))
      (i : U →ₗ[K] PowerSeries K),
      PowerSeries.constantCoeff r = y ∧ FiniteDimensional K S ∧ Polar r S B ∧
      Function.Injective (initialJets i (finrank K U)) ∧
      ∀ᶠ t in cofinite, liftsKernel a i F r S t) :
    ∃ x, Function.Injective (F x) := by
  let _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨y,g,r,S,i,b,f,u,j,o⟩ := ((ordinary_cofinite B).and k).exists
  subst y
  obtain ⟨t,d,x,w⟩ := ((u.separates_small (i:=i) l g j).and o).exists
  refine ⟨x,(injective_iff_map_eq_zero _).mpr ?_⟩
  rintro ⟨p,q⟩ e
  obtain ⟨v,r₀,i₀⟩ := w p q e
  obtain ⟨r₁,rfl⟩ := d v q r₀
  rw [i₀ r₁]
  rfl

end
end EPI.MovingZero.Binary
