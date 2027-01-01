import BiranIIAxisDivision
import Mathlib.RingTheory.Filtration

/-! Krull intersection on A/(x), using the point-ideal annihilator to descend. -/
namespace BiranII
noncomputable section
variable {A : Type*} [CommRing A] [IsNoetherianRing A]

theorem krull_torsion (I J : Ideal A) (a : A)
    (kill : ∀ s ∈ I, s*a ∈ J) (approx : ∀ n : ℕ, ∃ b ∈ J, a-b ∈ I^n) :
    a ∈ J := by
  let q := (J : Submodule A A).mkQ
  have e : q a ∈ (⨅ n : ℕ, I^n • ⊤ : Submodule A (A ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨b,hb,r⟩ := approx n
    have g : q b = 0 := (Submodule.Quotient.mk_eq_zero (J : Submodule A A)).mpr hb
    have t : (a-b) • q 1 = q a := by
      rw [← map_smul,smul_eq_mul,mul_one,map_sub,g,sub_zero]
    rw [← t]
    exact Submodule.smul_mem_smul r Submodule.mem_top
  obtain ⟨s,h⟩ := (I.mem_iInf_smul_pow_eq_bot_iff (q a)).mp e
  have z : q (s.val*a) = 0 := (Submodule.Quotient.mk_eq_zero (J : Submodule A A)).mpr (kill s.val s.property)
  rw [← smul_eq_mul,map_smul,h] at z
  exact (Submodule.Quotient.mk_eq_zero (J : Submodule A A)).mp z

end
end BiranII
