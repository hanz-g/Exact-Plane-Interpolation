import EPIPaperIMarkedSmoothAnnihilator

/-! One normalized column controls all base changes, both the jump ideal and every specializing kernel. -/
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

universe w

theorem one_vector {i : ι} (s : Function.Surjective ρ)
    (u : ∀ x, ρ x ≠ 0 → IsUnit x) (h : Pivot (A.map ρ) i) :
    ∃ z, z i = 1 ∧ maximal A = Ideal.span (Set.range (A *ᵥ z)) ∧
      ∀ {S : Type w} [CommRing S] (σ : P →+* S) (x : ι → S),
        A.map σ *ᵥ x = 0 ↔
          x = x i • (σ ∘ z) ∧ x i ∈ ((maximal A).map σ).annihilator := by
  obtain ⟨B,r⟩ := retract s u h
  obtain ⟨z,c,v⟩ := r.column
  have j : maximal A = Ideal.span (Set.range (A *ᵥ z)) := by
    refine le_antisymm (maximal_le A z i (by rw [c];exact isUnit_one)
      (fun j => Ideal.subset_span ⟨j,rfl⟩)) (Ideal.span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    exact r.entries v j
  exact ⟨z,c,j,r.kernel c v j⟩

end
end EPI.Incidence.Coble.MarkedSmooth
