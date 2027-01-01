import BiranIIPowers
import BiranIIReesChart

/-! A homogeneous denominator bound on all chart rings yields an
    invariant power of the original ideal. -/
namespace BiranII
noncomputable section
variable {A L : Type*} [CommRing A] [Field L] [Algebra A L]
  (I : Ideal A) (z : L)

def carries (J : Ideal A) (n : ℕ) : Prop :=
  ∀ a ∈ J, ∃ b ∈ I^n, z * algebraMap A L a = algebraMap A L b

theorem carries_mul {J : Ideal A} {r : ℕ} (h : carries I z J r) (s : ℕ) :
    carries I z (J * I^s) (r+s) := by
  intro a ha
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro b hb c hc
    obtain ⟨d,hd,e⟩ := h b hb
    exact ⟨d*c,by rw [pow_add]; exact Ideal.mul_mem_mul hd hc,by rw [map_mul,map_mul,← mul_assoc,e]⟩
  · intro b c hb hc
    obtain ⟨d,hd,e⟩ := hb
    obtain ⟨f,hf,g⟩ := hc
    exact ⟨d+f,add_mem hd hf,by rw [map_add,map_add,mul_add,e,g]⟩

theorem carries_sup {J H : Ideal A} (hj : J ≤ I) (hh : H ≤ I)
    {r s : ℕ} (h : carries I z (J^r) r) (g : carries I z (H^s) s) :
    carries I z ((J ⊔ H)^(r+s)) (r+s) := by
  intro a ha
  obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp (power_union hj hh r s ha)
  obtain ⟨d,hd,e⟩ := carries_mul I z h s b hb
  obtain ⟨f,hf,k⟩ := carries_mul I z g r c hc
  rw [Nat.add_comm s r] at hf
  exact ⟨d+f,add_mem hd hf,by rw [map_add,map_add,mul_add,e,k]⟩

theorem carries_one {a : A} (r : ℕ) {b : A}
    (hb : b ∈ I^r) (h : z * algebraMap A L a ^ r = algebraMap A L b) :
    carries I z ((Ideal.span {a})^r) r := by
  rw [Ideal.span_singleton_pow]
  intro c hc
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hc
  exact ⟨b*t,Ideal.mul_mem_right _ _ hb,by rw [map_mul,map_pow,← mul_assoc,h,map_mul]⟩
end
end BiranII
