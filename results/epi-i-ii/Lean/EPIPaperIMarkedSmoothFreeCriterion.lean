import EPIPaperIMarkedSmoothUniversalVector

/-! The annihilator detects the zero ideal from its abstract module structure. A one-dimensional residue kernel has a pivot. -/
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

theorem free_iff {J : Ideal Q} : Nonempty (Q ≃ₗ[Q] ↥J.annihilator) ↔ J = ⊥ := by
  constructor
  · rintro ⟨E⟩
    apply eq_bot_iff.mpr
    intro a ha
    change a = 0
    apply E.injective
    have f : a • E 1 = 0 := by
      apply Subtype.ext
      change a * (E 1).val = 0
      rw [mul_comm]
      exact (Submodule.mem_annihilator.mp (E 1).property) a ha
    rw [← E.map_smul,smul_eq_mul,mul_one] at f
    rw [f,map_zero]
  rintro rfl
  rw [Submodule.annihilator_bot]
  exact ⟨(Submodule.topEquiv : (⊤ : Submodule Q Q) ≃ₗ[Q] Q).symm⟩

omit [DecidableEq ι] [Fintype κ] in
theorem pivot_of_line {D : Matrix κ ι K}
    (E : K ≃ₗ[K] LinearMap.ker D.mulVecLin) : ∃ i, Pivot D i := by
  have n : (E 1).val ≠ 0 := fun x =>
    one_ne_zero (E.injective ((Subtype.ext x).trans (map_zero E).symm))
  obtain ⟨i,r⟩ := Function.ne_iff.mp n
  refine ⟨i,?_⟩
  intro x q t
  obtain ⟨a,u⟩ := E.surjective ⟨x,t⟩
  have b : a • (E 1).val = x := by
    have y : a • E 1 = ⟨x,t⟩ := by rw [← E.map_smul,smul_eq_mul,mul_one,u]
    exact congrArg Subtype.val y
  have z : a * (E 1).val i = 0 := (congrFun b i).trans q
  have g := (mul_eq_zero.mp z).resolve_right r
  rw [← b,g,zero_smul]

end
end EPI.Incidence.Coble.MarkedSmooth
