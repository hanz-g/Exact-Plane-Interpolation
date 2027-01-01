import BiranIICechEuler

/-! Affine Čech formulation of the gluing argument in Paper II, Theorem A. It requires no
separate choice of local charts or Euler parameter. -/
namespace BiranII
open Module
noncomputable section
universe u
variable {K A : Type u} {L ι ρ : Type*} [Field K] [CharZero K]
  [CommRing A] [Algebra K A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
  (B : ρ → Type*) [∀ j, CommRing (B j)] [∀ j, Algebra K (B j)] [∀ j, Algebra (B j) L]
  [∀ j, IsScalarTower K (B j) L] [∀ j, IsDomain (B j)] [∀ j, IsNoetherianRing (B j)]
  [∀ j, IsIntegrallyClosed (B j)] [∀ j, IsFractionRing (B j) L] (v : ρ → L) (hv : ∀ j, v j ≠ 0)
  [Fintype ι] [Nonempty ι] (p : A →ₐ[K] K) (n : ι → ℕ) {k : ℕ}

theorem cech_gluing (sm : smoothLift K A) (dim : ∀ z : A →ₐ[K] K, dimensionTwo z)
    (sep : ∀ d, (∀ z : A →ₐ[K] K, z d = 0) → d = 0)
    (t : framesCompatible (unmodifiedCover K A B v hv) (oldStalks K A B L))
    (h₂ : Subsingleton (cechHTwo (unmodifiedCover K A B v hv) (oldStalks K A B L)))
    (hc : critical (jetLength n) k)
    (q : ι → K × K) (hi : planeDim n q k = 0)
    (hb : Subsingleton (bubbleCokernel n q k))
    (ho : exactSpace K (singleCoefficients B v hv p k) (cechEuler (unmodifiedCover K A B v hv) (oldStalks K A B L) - tri k))
    (ho' : tri k < jetLength n → exactSpace K (singleCoefficients B v hv p (k+1))
      (cechEuler (unmodifiedCover K A B v hv) (oldStalks K A B L) - tri (k+1))) :
    principalOn (chartEval (fun z : A →ₐ[K] K => z)) (fun x : ι → A →ₐ[K] K =>
      Function.Injective x ∧ exactSpace K (cechZero (blowupCover B v hv n x))
        (cechEuler (unmodifiedCover K A B v hv) (oldStalks K A B L) - jetLength n)) := by
  simp only [cech_index _ _ h₂] at ho ho' ⊢
  exact coefficient_gluing B v hv p n sm dim sep (old_transition K A B v hv t)
    (finrank K (cechHOne (unmodifiedCover K A B v hv) (oldStalks K A B L))) hc q hi hb ho ho'

end
end BiranII
