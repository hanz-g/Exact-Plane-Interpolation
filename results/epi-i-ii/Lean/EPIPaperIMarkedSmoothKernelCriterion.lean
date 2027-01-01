import EPIPaperIMarkedSmoothFreeCriterion

/-! The kernel module over an arbitrary test algebra detects the vanishing of the determinant ideal. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
universe u w
variable {K P : Type u} {Q : Type w} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

attribute [local instance] RingHom.ker_isPrime

open Matrix
variable [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {A : Matrix κ ι P} {ρ : P →+* K}

theorem kernel_coefficient (σ : P →+* Q) {i : ι}
    (s : Function.Surjective ρ) (u : ∀ x, ρ x ≠ 0 → IsUnit x)
    (h : Pivot (A.map ρ) i) :
    ∃ E : LinearMap.ker (A.map σ).mulVecLin ≃ₗ[Q] ↥((maximal A).map σ).annihilator,
      ∀ x, (E x).val = x.val i := by
  let D := LinearMap.ker (A.map σ).mulVecLin
  let J := ((maximal A).map σ).annihilator
  obtain ⟨z,c,_,r⟩ := one_vector.{w} s u h
  have m := fun x : D => (r σ x.val).mp x.property
  let p : D →ₗ[Q] Q := (LinearMap.proj i).comp D.subtype
  let q := p.codRestrict J (fun x => (m x).2)
  have a₁ : Function.Injective q := by
    intro x y d
    have v : x.val i = y.val i := congrArg Subtype.val d
    exact Subtype.ext ((m x).1.trans ((congrArg (· • (σ ∘ z)) v).trans (m y).1.symm))
  have a₂ : Function.Surjective q := by
    intro y
    let x := y.val • (σ ∘ z)
    have n : x i = y.val := by simp [x,c]
    have l : A.map σ *ᵥ x = 0 :=
      (r σ x).mpr (by rw [n]; exact ⟨rfl,y.property⟩)
    exact ⟨⟨x,l⟩,Subtype.ext n⟩
  exact ⟨LinearEquiv.ofBijective q ⟨a₁,a₂⟩,fun _ => rfl⟩

theorem zero_matrix_test (σ : P →+* Q) {i : ι}
    (s : Function.Surjective ρ) (u : ∀ x, ρ x ≠ 0 → IsUnit x)
    (h : Pivot (A.map ρ) i) :
    Nonempty (Q ≃ₗ[Q] LinearMap.ker (A.map σ).mulVecLin) ↔ maximal A ≤ RingHom.ker σ := by
  obtain ⟨E,_⟩ := kernel_coefficient σ s u h
  rw [← Ideal.map_eq_bot_iff_le_ker,← free_iff]
  exact ⟨fun ⟨f⟩ => ⟨f.trans E⟩,fun ⟨f⟩ => ⟨f.trans E.symm⟩⟩

end
end EPI.Incidence.Coble.MarkedSmooth
