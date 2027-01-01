import EPIPaperICobleSecondBlowupRelationSaturation
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Localization.Integral
import TauCeti.RingTheory.Localization.Away.Basic

/-! The recovered relation kernel, on evaluation at the genuine affine Rees
ratio in the ordinary localization. The next module transports exactly this
kernel to the native homogeneous chart with its existing affineBlowup map. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open Polynomial
open scoped Polynomial
universe u
variable {A : Type u} [CommRing A] [IsDomain A]

def seamRelationIdeal (a b : A) : Ideal A[X] :=
  Ideal.span (Set.singleton (C a*X-C b))

def seamEval (a b : A) : A[X] →ₐ[A] Localization.Away a :=
  Polynomial.aeval (TauCeti.Localization.divBy b a : Localization.Away a)

theorem seamEval_ker (a b : A) (ha : a ≠ 0)
    (hreg : ∀ x : A, b*x ∈ Ideal.span (Set.singleton a) → x ∈ Ideal.span (Set.singleton a)) :
    RingHom.ker (seamEval a b).toRingHom = seamRelationIdeal a b := by
  let S := Localization.Away a
  let α : A →+* S := algebraMap A S
  let ξ : S := TauCeti.Localization.divBy b a
  let F := C a*X-C b
  have hξ : α a * ξ = α b :=
    TauCeti.Localization.algebraMap_mul_divBy (S := S) b a
  change RingHom.ker (seamEval a b).toRingHom = Ideal.span (Set.singleton F)
  apply le_antisymm
  · intro p hp
    have he : Polynomial.aeval ξ p = 0 := RingHom.mem_ker.mp hp
    have hroot : (p.map α).IsRoot ξ := by
      change (p.map α).eval ξ = 0
      rw [Polynomial.eval_map]
      exact (Polynomial.aeval_def ξ p).symm.trans he
    obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    let q₀ := IsLocalization.integerNormalization (Submonoid.powers a) q
    obtain ⟨d,hd,hden⟩ := IsLocalization.integerNormalization_spec (Submonoid.powers a) q
    obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff d a).mp hd
    have hDen : q₀.map α = C (α (a^n)) * q := by
      simpa only [Algebra.smul_def, Polynomial.algebraMap_apply] using hden
    have hF : F.map α = C (α a) * (X-C ξ) := by
      change (C a * X - C b).map α = _
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.map_C, mul_sub, ← C_mul, hξ]
    have hi : Function.Injective (Polynomial.map α) :=
      Polynomial.map_injective α
        (IsLocalization.injective (S := S) (powers_le_nonZeroDivisors_of_noZeroDivisors ha))
    have hClear : (C a)^(n+1) * p = F * q₀ := by
      apply hi
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, hq, hDen, hF,
        map_pow α, map_pow Polynomial.C, pow_succ]
      ring
    exact cobleSecondRelation_cancel_pow a b ha hreg p (n+1)
      (Ideal.mem_span_singleton.mpr ⟨q₀,hClear⟩)
  · apply Ideal.span_le.mpr
    intro p hp
    have hp' : p = F := Set.mem_singleton_iff.mp hp
    subst p
    apply RingHom.mem_ker.mpr
    change Polynomial.aeval ξ (C a*X-C b) = 0
    have hEvalCoeff : algebraMap A S a * ξ = algebraMap A S b := hξ
    simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hEvalCoeff, sub_self]

end EPIPaperI.CobleSecondBlowupChart
