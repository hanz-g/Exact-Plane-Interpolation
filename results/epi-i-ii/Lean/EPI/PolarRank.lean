import EPI.PolarDual

/-! Independent leading families imply a rank bound for a parameterized
sum of simple tensors plus a regular remainder. Strict inequalities between
the pole orders are not needed once the chosen terms all have poles. -/
namespace EPI.Polar
open Matrix Module LinearMap
noncomputable section
set_option autoImplicit false

variable {J : Type*} [Fintype J] [DecidableEq J]

open Filter
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

structure Witness (M : K → V →ₗ[K] W) (w : J → ℕ) (v : J → K → W)
    (f : J → K → Dual K V) : Prop where
  positive : ∀ i, 0 < w i
  left : ∀ (i : J) (c : Dual K W), Regular (fun t => c (v i t))
  right : ∀ (i : J) (x : V), Regular (fun t => f i t x)
  remainder : ∀ (c : Dual K W) (x : V), ∃ h : K → K, Regular h ∧
    ∀ᶠ t in cofinite, c (M t x) =
      (∑ i, c (v i t) * ((t^(w i))⁻¹ * f i t x)) + h t

theorem Witness.rank [FiniteDimensional K V] {M : K → V →ₗ[K] W} {w : J → ℕ}
    {v : J → K → W} {f : J → K → Dual K V} (h : Witness M w v f)
    (hv : LinearIndependent K (fun i => v i 0)) (hf : LinearIndependent K (fun i => f i 0)) :
    ∀ᶠ t in cofinite, Fintype.card J ≤ finrank K (range (M t)) := by
  obtain ⟨c,hc⟩ := test_vectors hv
  obtain ⟨x,hx⟩ := test_forms hf
  choose r p q using fun i j => h.remainder (c i) (x j)
  let A := fun t => Matrix.of (fun i j => c i (v j t))
  let B := fun t => Matrix.of (fun i j => f i t (x j))
  let H := fun t => Matrix.of (fun i j => r i j t)
  have a : Entries A := fun i j => h.left j (c i)
  have b : Entries B := fun i j => h.right i (x j)
  have u : Entries H := fun i j => p i j
  have a₀ : A 0 = 1 := by ext i j;rw [Matrix.one_apply];exact hc i j
  have b₀ : B 0 = 1 := by ext i j;rw [Matrix.one_apply];exact hx i j
  have g : ∀ᶠ t in cofinite, sample c x (M t) = A t * divide w B t + H t := by
    have e : ∀ᶠ t in cofinite, ∀ i j, c i (M t (x j)) =
        (∑ k, c i (v k t) * ((t^(w k))⁻¹ * f k t (x j))) + r i j t :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => q i j
    filter_upwards [e] with t et
    ext i j
    rw [Matrix.add_apply,Matrix.mul_apply]
    exact et i j
  have m := pole_minor a b u (by simp [a₀]) (by simp [b₀]) h.positive
  filter_upwards [g,m] with t e l
  exact sample_rank (c:=c) (x:=x) (by rwa [e])

end
end EPI.Polar
