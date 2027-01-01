import BiranIIInverseChart
import BiranIIStalk

/-! A rational function regular on an affine distinguished open
is obtained by clearing one finite power of its defining equation.
Only the already established existence of points is used. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
  [Uncountable K] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem vanishing_power (J : Ideal A) (d : A)
    (h : ∀ p : A →ₐ[K] K, (∀ b ∈ J, p b = 0) → p d = 0) :
    ∃ r : ℕ, d^r ∈ J := by
  apply Ideal.mem_radical_iff.mp
  rw [Ideal.radical_eq_sInf]
  rw [Submodule.mem_sInf]
  intro P hp
  obtain ⟨e,g⟩ := hp
  let _ : Ideal.IsPrime P := g
  let t := Ideal.Quotient.mkₐ K P
  have hm : t d = 0 := by
    apply affine_separates (K := K)
    intro p
    exact h (p.comp t) (fun b hb => by
      change p (Ideal.Quotient.mk P b) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (e hb),map_zero])
  exact Ideal.Quotient.eq_zero_iff_mem.mp hm

variable {L : Type*} [Field L] [Algebra A L]

def denominatorIdeal (A : Type*) [CommRing A] [Algebra A L] (z : L) : Ideal A where
  carrier := {b | ∃ a : A, z * algebraMap A L b = algebraMap A L a}
  zero_mem' := ⟨0,by rw [map_zero,mul_zero]⟩
  add_mem' := by
    rintro b c ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by rw [map_add,mul_add,hu,hv,map_add]⟩
  smul_mem' := by
    rintro c b ⟨u,hu⟩
    exact ⟨c*u,by rw [smul_eq_mul,map_mul,map_mul,mul_left_comm,hu]⟩

theorem clear_regular (d : A) (z : L) (h : ∀ p : A →ₐ[K] K, p d ≠ 0 → stalkOrder p 0 z) :
    ∃ r : ℕ, ∃ a : A, z * (algebraMap A L d)^r = algebraMap A L a := by
  have e : ∀ p : A →ₐ[K] K, (∀ b ∈ denominatorIdeal A z, p b = 0) → p d = 0 := by
    intro p hp
    by_contra ne
    obtain ⟨a,b,_,hn,he⟩ := h p ne
    exact hn (hp b ⟨a,he⟩)
  obtain ⟨r,a,ha⟩ := vanishing_power (denominatorIdeal A z) d e
  exact ⟨r,a,by rw [← map_pow];exact ha⟩

end
end BiranII
