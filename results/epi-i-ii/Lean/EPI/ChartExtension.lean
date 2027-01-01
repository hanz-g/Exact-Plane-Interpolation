import BiranIIReesClosedIdealGamma
import BiranIIReesTwoGeneratorChart
import BiranIIReesChartPrincipal

/-! A denominator test for the extension of an arbitrary ideal J
on a genuine principal chart of the blowup of I. The two ideals need
not have the same exponent or the same support. -/
namespace EPI.ChartExtension
open BiranII
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]

theorem clear_extended (I J : Ideal A) (f : A →+* B) (a : A) (ha : a ∈ I)
    (clear : ∀ x : B, ∃ k : ℕ, ∃ b ∈ I ^ k, f a ^ k * x = f b)
    (x : B) (hx : x ∈ J.map f) :
    ∃ k : ℕ, ∃ b ∈ I ^ k * J, f a ^ k * x = f b := by
  change x ∈ Submodule.span B (f '' (J : Set A)) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b,hb,rfl⟩ := hx
    exact ⟨0,b,by simpa using hb,by simp⟩
  | zero => exact ⟨0,0,zero_mem _,by simp⟩
  | add x y _ _ ux uy =>
    obtain ⟨k,b,hb,eb⟩ := ux
    obtain ⟨l,c,hc,ec⟩ := uy
    refine ⟨k+l,a^l * b + a^k * c,add_mem ?_ ?_,?_⟩
    · rw [add_comm,pow_add,mul_assoc]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha _) hb
    · rw [pow_add,mul_assoc]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha _) hc
    · rw [map_add,map_mul,map_mul,map_pow,map_pow,← eb,← ec,pow_add]
      ring
  | smul u x _ ih =>
    obtain ⟨k,b,hb,eb⟩ := clear u
    obtain ⟨l,c,hc,ec⟩ := ih
    refine ⟨k+l,b*c,?_,?_⟩
    · rw [pow_add,mul_assoc]
      exact Ideal.mul_mem_mul hb hc
    · rw [smul_eq_mul,map_mul,← eb,← ec,pow_add]
      ring

variable (I : Ideal A) (t : actualReesIndex I)

theorem clear_chart (x : actualReesChart I t) :
    ∃ k : ℕ, ∃ b ∈ I ^ k, algebraMap A (actualReesChart I t) t.val ^ k * x =
      algebraMap A (actualReesChart I t) b := by
  let e := reesActualChartToAffineBlowup I t
  obtain ⟨k,b,hb,h⟩ := Ideal.exists_pow_mul_eq_algebraMap_affineBlowup t.property.1 (e x)
  refine ⟨k,b,hb,e.injective ?_⟩
  rw [map_mul,map_pow,e.commutes,e.commutes]
  exact h

theorem contract_chart [IsDomain A] (J : Ideal A) (g : A)
    (h : algebraMap A (actualReesChart I t) g ∈ J.map (algebraMap A (actualReesChart I t))) :
    ∃ k : ℕ, t.val ^ k * g ∈ I ^ k * J := by
  obtain ⟨k,b,hb,e⟩ := clear_extended I J _ _ t.property.1 (clear_chart I t) _ h
  have eq : t.val ^ k * g = b := actualReesChart_coeff_injective I t (by
    rw [map_mul,map_pow];exact e)
  exact ⟨k,eq.symm ▸ hb⟩

theorem global_bijective [IsDomain A] (hp : hasChartPair I) :
    Function.Bijective (algebraMap A (reesProjGamma I)) := by
  obtain ⟨a,ha,_,_,h,_,_⟩ := id hp
  exact projRead_bijective (I := I) (actualReesProjRead I) hp
    ⟨⟨a,ha,h⟩,actualReesProjRead_injective I _⟩

end
end EPI.ChartExtension
