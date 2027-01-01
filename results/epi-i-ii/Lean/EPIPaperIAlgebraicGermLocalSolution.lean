import EPIPaperIAlgebraicGermUniformizer

/-! The series map is centered on the polynomial fiber and extends over its local ring. -/
namespace EPI.Incidence.Coble.AlgebraicGerm
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Implicit
open EPI.Incidence.Coble.MarkedSmooth
open IsLocalRing
universe u
variable {K : Type u} [Field K] {ι κ : Type}
variable {F : κ → Expression ι} {x : ι → K}

open MarkedSlice
attribute [local instance] RingHom.ker_isPrime
variable {A : Type u} [CommRing A]

open PowerSeries
variable {y : ι → PowerSeries K}

theorem solution_point (c : constantCoeff ∘ y = x) (a : Pol K ι) :
    constantCoeff (put C X y a) = center x a := by
  have q : constantCoeff.comp (put C X y) = center x := by
    apply MvPolynomial.ringHom_ext
    · intro v
      rw [RingHom.comp_apply,put_c,center,put_c,constantCoeff_C]
      rfl
    rintro (_|i)
    · rw [RingHom.comp_apply,put,MvPolynomial.eval₂Hom_X',center,put,MvPolynomial.eval₂Hom_X']
      exact constantCoeff_X
    rw [RingHom.comp_apply,put,MvPolynomial.eval₂Hom_X',center,put,MvPolynomial.eval₂Hom_X']
    exact congrFun c i
  exact DFunLike.congr_fun q a

abbrev RingAt (F : κ → Expression ι) (x : ι → K) := Pol K ι ⧸ relations F x
abbrev toRing (F : κ → Expression ι) (x : ι → K) := Ideal.Quotient.mk (relations F x)

theorem solution_map (b : run F X y = C ∘ run F 0 x)
    (c : constantCoeff ∘ y = x) (ρ : RingAt F x →+* K)
    (p : ∀ a, ρ (toRing F x a) = center x a) :
    ∃ φ : RingAt F x →+* PowerSeries K, (∀ a, φ (toRing F x a) = put C X y a) ∧
      ∀ a, constantCoeff (φ a) = ρ a := by
  have e : relations F x ≤ RingHom.ker (put C X y) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,constraint_value,b,Function.comp_apply,sub_self]
  refine ⟨Ideal.Quotient.lift _ _ e,fun _ => rfl,?_⟩
  intro r
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
  exact (solution_point c a).trans (p _).symm

theorem localize (ρ : A →+* K) (φ : A →+* PowerSeries K)
    (h : ∀ a, constantCoeff (φ a) = ρ a) :
    ∃ σ : Local ρ →+* PowerSeries K,
      (∀ a, σ (algebraMap A (Local ρ) a) = φ a) ∧ ∀ z, constantCoeff (σ z) = MarkedSmooth.value ρ z := by
  have u : ∀ a : (RingHom.ker ρ).primeCompl, IsUnit (φ a) := fun a =>
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr
      (fun e => a.2 ((h a).symm.trans e)))
  let σ : Local ρ →+* PowerSeries K := IsLocalization.lift u
  have r : ∀ a, σ (algebraMap A (Local ρ) a) = φ a := IsLocalization.lift_eq u
  have e : constantCoeff.comp σ = MarkedSmooth.value ρ := by
    apply IsLocalization.ringHom_ext (RingHom.ker ρ).primeCompl
    ext a
    exact (congrArg constantCoeff (r a)).trans ((h a).trans (MarkedSmooth.value_map ρ _).symm)
  exact ⟨σ,r,fun z => DFunLike.congr_fun e z⟩

end
end EPI.Incidence.Coble.AlgebraicGerm
