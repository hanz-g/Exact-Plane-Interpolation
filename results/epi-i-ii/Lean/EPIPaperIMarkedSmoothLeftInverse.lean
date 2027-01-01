import EPIPaperIMarkedSmoothNormalized

/-! Lifting an injection of vector spaces to a split injection by correcting a lifted left inverse. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
variable {K P Q : Type*} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

attribute [local instance] RingHom.ker_isPrime

open Matrix
variable [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {A : Matrix κ ι P} {ρ : P →+* K}

omit [DecidableEq ι] in
theorem split_injection (D : (ι → P) →ₗ[P] (κ → P))
    (E : (ι → K) →ₗ[K] (κ → K)) (s : Function.Surjective ρ)
    (u : ∀ x, ρ x ≠ 0 → IsUnit x)
    (e : ∀ x, ρ ∘ D x = E (ρ ∘ x)) (h : Function.Injective E) :
    ∃ B : (κ → P) →ₗ[P] (ι → P), ∀ x, B (D x) = x := by
  classical
  obtain ⟨F,q⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  let M := LinearMap.toMatrix' F
  choose L hl using fun i j => s (M i j)
  let W : Matrix ι κ P := Matrix.of L
  have t : W.map ρ = M := Matrix.ext hl
  have b (x) : ρ ∘ (W.mulVecLin.comp D) x = LinearMap.id (R:=K) (M:=ι → K) (ρ ∘ x) := by
    change ρ ∘ (W *ᵥ (D x)) = ρ ∘ x
    rw [mulVec_map,t,e]
    exact (LinearMap.toMatrix'_mulVec F _).trans (DFunLike.congr_fun q _)
  let T := LinearEquiv.ofBijective _ (square_lift _ _ b Function.surjective_id u)
  exact ⟨T.symm.toLinearMap.comp W.mulVecLin,fun x => T.symm_apply_apply x⟩

end
end EPI.Incidence.Coble.MarkedSmooth
