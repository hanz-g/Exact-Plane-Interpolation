import BiranIIPowerSeriesAdicCompleteWarm
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! A formal branch through the chosen rational point of an étale affine parameter. Formal
smoothness and coefficientwise completeness give a lift sending the parameter to X with the
prescribed residue. -/
namespace BiranII.EtaleFormalParameterLift
open BiranII.PowerSeriesAdicCompleteWarm
set_option autoImplicit false
noncomputable section
universe u

theorem actual_etale_formal_parameter_lift
    {k R : Type u} [Field k] [CommRing R]
    (β : Polynomial k →+* R) (r : R →+* k)
    (hEt : β.Etale) (hr : r.comp β = Polynomial.evalRingHom (0 : k)) :
    ∃ g : R →+* PowerSeries k,
      g.comp β = Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X ∧
      PowerSeries.constantCoeff.comp g = r := by
  let B := PowerSeries k
  let X : B := PowerSeries.X
  let I : Ideal B := Ideal.span ({X} : Set B)
  let q : Polynomial k →+* B := Polynomial.eval₂RingHom PowerSeries.C X
  let _ : Algebra (Polynomial k) R := β.toAlgebra
  let _ : Algebra (Polynomial k) B := q.toAlgebra
  let _ : Algebra.Etale (Polynomial k) R := hEt.toAlgebra
  let _ : IsAdicComplete I B := actual_powerSeries_Xadic_complete k
  let f : R →ₐ[Polynomial k] B ⧸ I :=
    { toRingHom := (Ideal.Quotient.mk I).comp ((PowerSeries.C : k →+* B).comp r)
      commutes' := by
        intro x
        change Ideal.Quotient.mk I (PowerSeries.C (r (β x))) = Ideal.Quotient.mk I (q x)
        have hR : r (β x) = x.eval 0 := congrArg (fun F : Polynomial k →+* k => F x) hr
        have hP : PowerSeries.constantCoeff (q x) = x.eval 0 := by
          change PowerSeries.constantCoeff (x.eval₂ PowerSeries.C X) = x.eval 0
          rw [Polynomial.hom_eval₂,PowerSeries.constantCoeff_comp_C]
          change x.eval₂ (RingHom.id k) (PowerSeries.constantCoeff PowerSeries.X) = x.eval 0
          rw [PowerSeries.constantCoeff_X]; rfl
        apply Ideal.Quotient.eq.mpr
        change PowerSeries.C (r (β x)) - q x ∈ Ideal.span ({X} : Set B)
        rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,map_sub,
          PowerSeries.constantCoeff_C,hR,hP,sub_self] }
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨g.toRingHom,?_ ,?_⟩
  · apply RingHom.ext
    intro x
    exact g.commutes x
  · apply RingHom.ext
    intro x
    have h : Ideal.Quotient.mk I (g x) = Ideal.Quotient.mk I (PowerSeries.C (r x)) :=
      congrArg (fun F : R →ₐ[Polynomial k] B ⧸ I => F x) hg
    have hm : g x - PowerSeries.C (r x) ∈ I := Ideal.Quotient.eq.mp h
    change g x - PowerSeries.C (r x) ∈ Ideal.span ({X} : Set B) at hm
    rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,map_sub,
      PowerSeries.constantCoeff_C,sub_eq_zero] at hm
    exact hm

end
end BiranII.EtaleFormalParameterLift
