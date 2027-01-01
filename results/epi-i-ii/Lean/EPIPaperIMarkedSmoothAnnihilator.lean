import EPIPaperIMarkedSmoothBaseChange

/-! After any base change the kernel is the annihilator of the extended maximal-minor ideal, via its pivot coefficient. -/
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

variable {B : (κ → P) →ₗ[P] (ι → P)} {i : ι} {z : ι → P}

omit [Fintype κ] in
theorem column_annihilator (h : maximal A = Ideal.span (Set.range (A *ᵥ z)))
    (σ : P →+* Q) (c : Q) :
    A.map σ *ᵥ (c • (σ ∘ z)) = 0 ↔ c ∈ ((maximal A).map σ).annihilator := by
  rw [mulVec_smul,← MarkedSlice.mulVec_map,h,Ideal.map_span,← Set.range_comp]
  change _ ↔ c ∈ (Submodule.span Q (Set.range (σ ∘ (A *ᵥ z)))).annihilator
  rw [Submodule.mem_annihilator_span]
  constructor
  · intro e
    rintro ⟨_,j,rfl⟩
    exact congrFun e j
  intro e
  exact funext fun j => e ⟨_,j,rfl⟩

theorem Retraction.kernel (h : Retraction A i B) (p : z i = 1)
    (v : B (A *ᵥ z) = 0) (w : maximal A = Ideal.span (Set.range (A *ᵥ z)))
    (σ : P →+* Q) (x : ι → Q) :
    A.map σ *ᵥ x = 0 ↔ x = x i • (σ ∘ z) ∧ x i ∈ ((maximal A).map σ).annihilator := by
  rw [← column_annihilator w]
  constructor
  · intro r
    have b := h.base p v σ r
    exact ⟨b,by rw [← b,r]⟩
  exact fun ⟨e,r⟩ => by rw [e]; exact r

end
end EPI.Incidence.Coble.MarkedSmooth
