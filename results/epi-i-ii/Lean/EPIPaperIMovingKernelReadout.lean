import EPIPaperIMovingSeparationAtAPole

/-! A lift of the kernel alone suffices. Neither a simultaneous basis nor a rank equality of ambient spaces is used -/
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

def liftsKernel (a : ℕ) (i : U →ₗ[K] PowerSeries K)
    (F : ∀ x : ι, (V x × U) →ₗ[K] T x)
    (r : PowerSeries K) (S : Submodule K (Binary K)) (t : K) : Prop :=
  ∃ x : ι, ∀ w : V x, ∀ u : U, F x (w,u) = 0 →
    ∃ b : S, read r a t b.val = i u ∧ (b = 0 → w = 0)

theorem kernel_readout [CharZero K] [FiniteDimensional K Z]
    (F : ∀ x : ι, (V x × U) →ₗ[K] T x) (l : finrank K Z + finrank K U ≤ a)
    (h : divide Z (Polynomial.C PowerSeries.X) = ⊥)
    (j : Function.Injective (initialJets i (finrank K U)))
    (k : ∀ᶠ y in cofinite, ∃ (r : PowerSeries K) (S : Submodule K (Binary K)),
      PowerSeries.constantCoeff r = y ∧ FiniteDimensional K S ∧
      divide S (Polynomial.X - Polynomial.C r) ≤ Z ∧
      ∀ᶠ t in cofinite, liftsKernel a i F r S t) :
    ∃ x, Function.Injective (F x) := by
  let _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨y,g,r,S,b,f,u,o⟩ := ((separate_at_pole l h j).and k).exists
  obtain ⟨t,d,x,w⟩ := ((g r b S f u).and o).exists
  refine ⟨x,(injective_iff_map_eq_zero _).mpr ?_⟩
  rintro ⟨p,q⟩ e
  obtain ⟨v,r₀,i₀⟩ := w p q e
  obtain ⟨r₁,rfl⟩ := d v q r₀
  rw [i₀ r₁]
  rfl

end
end EPI.MovingZero.Binary
