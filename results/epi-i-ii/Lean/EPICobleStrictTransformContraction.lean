import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! Affine contraction for the local strict transform. This is the
algebraic step after an actual Rees chart has read F = u² g, with the
exceptional coordinate u regular, and g nonzero-divisor modulo u.
No identification of an actual geometric ideal is assumed. -/
namespace EPI.CobleStrictTransformContraction

universe u
variable {R : Type u} [CommRing R]

theorem principal_mem_of_exceptional_mul_mem (a f z : R) (ha : IsRegular a)
    (hf : IsRegular (Ideal.Quotient.mk (Ideal.span ({a} : Set R)) f))
    (hz : a*z ∈ Ideal.span ({f} : Set R)) : z ∈ Ideal.span ({f} : Set R) := by
  let J : Ideal R := Ideal.span ({a} : Set R)
  let q := Ideal.Quotient.mk J
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hz
  have hJa : a ∈ J :=
    (show a ∈ Ideal.span ({a} : Set R) from Ideal.subset_span (by simp))
  have hqa : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hJa
  have hfq : q f * q w = 0 := by
    rw [← map_mul, ← hw, map_mul, hqa, zero_mul]
  have hqw : q w = 0 := hf.left (hfq.trans (mul_zero (q f)).symm)
  have hwJ : w ∈ Ideal.span ({a} : Set R) := Ideal.Quotient.eq_zero_iff_mem.mp hqw
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hwJ
  have hl : a*z = a*(f*r) := hw.trans
    ((congrArg (fun x : R => f*x) hr).trans (by ac_rfl))
  exact Ideal.mem_span_singleton.mpr ⟨r,ha.left hl⟩

theorem principal_mem_of_exceptional_pow_mul_mem (a f z : R) (ha : IsRegular a)
    (hf : IsRegular (Ideal.Quotient.mk (Ideal.span ({a} : Set R)) f)) (n : ℕ)
    (hz : a^n*z ∈ Ideal.span ({f} : Set R)) : z ∈ Ideal.span ({f} : Set R) := by
  induction n with
  | zero => simpa only [pow_zero, one_mul] using hz
  | succ n ih =>
    apply ih
    apply principal_mem_of_exceptional_mul_mem a f (a^n*z) ha hf
    have h : a*(a^n*z) = a^(n+1)*z := by
      rw [pow_succ]
      ac_rfl
    exact h.symm ▸ hz

/-- Contraction from the literal localization at the chart's exceptional
coordinate removes exactly the named exceptional factor from F=u²g.
The regularity hypothesis modulo u excludes any further saturation. -/
theorem principal_total_transform_contract (a f F : R) (ha : IsRegular a)
    (hf : IsRegular (Ideal.Quotient.mk (Ideal.span ({a} : Set R)) f))
    (hF : F = a^2*f) :
    Ideal.comap (algebraMap R (Localization.Away a))
      (Ideal.map (algebraMap R (Localization.Away a)) (Ideal.span ({F} : Set R))) =
        Ideal.span ({f} : Set R) := by
  ext z
  rw [Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers a)]
  constructor
  · rintro ⟨r,⟨n,rfl⟩,hz⟩
    apply principal_mem_of_exceptional_pow_mul_mem a f z ha hf n
    obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hz
    exact Ideal.mem_span_singleton.mpr ⟨a^2*v, hv.trans (by rw [hF]; ac_rfl)⟩
  · intro hz
    obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hz
    refine ⟨a^2,⟨2,rfl⟩, Ideal.mem_span_singleton.mpr ⟨v,?_⟩⟩
    rw [hv, hF, mul_assoc]

end EPI.CobleStrictTransformContraction
