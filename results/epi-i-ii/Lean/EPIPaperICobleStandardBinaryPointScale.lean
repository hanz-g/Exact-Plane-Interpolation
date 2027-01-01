import EPIPaperICobleStandardBinaryProjAtlas
import EPIPaperICobleStandardBinaryProjPolynomialChart
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! R-points of the actual standard binary Proj are compared on its
true chart D₊(X₀). Common unit rescaling of two homogeneous coordinate
pairs does not change that morphism. The value ring can be the localized
actual common W τ-chart. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (D : Type u) [CommRing D] {R : Type u} [CommRing R]
private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 2) D
private abbrev X (i : Fin 2) : MvPolynomial (Fin 2) D := MvPolynomial.X i
private abbrev H := standardBinaryChartRing D 0
private theorem hx (i : Fin 2) : X D i∈G D 1 := MvPolynomial.isHomogeneous_X D i

theorem standardBinaryChartZero_ringHom_ext
    (f g : H D →+* R)
    (hC : ∀ d : D, f (algebraMap D (H D) d)=g (algebraMap D (H D) d))
    (hX : f (TauCeti.MvPolynomial.awayXRatio (R := D) 0 1)=
      g (TauCeti.MvPolynomial.awayXRatio (R := D) 0 1)) : f=g := by
  obtain ⟨E,hEC,hEX⟩ := standardBinaryChart_polynomial D 0
  have h₀ (d : D) : E.symm (Polynomial.C d)=algebraMap D (H D) d :=
    E.symm_apply_eq.mpr (hEC d).symm
  have h₁ : E.symm Polynomial.X=TauCeti.MvPolynomial.awayXRatio (R := D) 0 1 :=
    E.symm_apply_eq.mpr hEX.symm
  have h : f.comp E.symm.toRingHom=g.comp E.symm.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro d
      change f (E.symm (Polynomial.C d))=g (E.symm (Polynomial.C d))
      rw [h₀]
      exact hC d
    · change f (E.symm Polynomial.X)=g (E.symm Polynomial.X)
      rw [h₁]
      exact hX
  ext z
  have hz := RingHom.congr_fun h (E z)
  simpa only [RingHom.comp_apply,RingEquiv.coe_toRingHom,RingEquiv.symm_apply_apply] using hz

private theorem lift_const (f : MvPolynomial (Fin 2) D →+* R)
    (hf : IsUnit (f (X D 0))) (c : D) :
    Away.lift (G D) f hf (algebraMap D (H D) c)=f (MvPolynomial.C c) := by
  rw [← Away.mk_zero_eq_algebraMap (𝒜 := G D) (hx D 0) c,Away.lift_mk,pow_zero]
  simp

private theorem lift_ratio (f : MvPolynomial (Fin 2) D →+* R)
    (hf : IsUnit (f (X D 0))) :
    Away.lift (G D) f hf (TauCeti.MvPolynomial.awayXRatio (R := D) 0 1)=
      f (X D 1)*(↑(hf.unit⁻¹) : R) := by
  rw [TauCeti.MvPolynomial.awayXRatio_def,Away.lift_mk,pow_one]

theorem standardBinaryPointZero_common_scale
    (f g : MvPolynomial (Fin 2) D →+* R)
    (hf : IsUnit (f (X D 0))) (hg : IsUnit (g (X D 0))) (k : Rˣ)
    (hC : ∀ d : D, g (MvPolynomial.C d)=f (MvPolynomial.C d))
    (h₀ : g (X D 0)=(k : R)*f (X D 0))
    (h₁ : g (X D 1)=(k : R)*f (X D 1)) :
    Spec.map (CommRingCat.ofHom (Away.lift (G D) f hf)) ≫ standardBinaryChartArrow D 0 =
      Spec.map (CommRingCat.ofHom (Away.lift (G D) g hg)) ≫ standardBinaryChartArrow D 0 := by
  have h : Away.lift (G D) f hf=Away.lift (G D) g hg := by
    apply standardBinaryChartZero_ringHom_ext D
    · intro d
      rw [lift_const,lift_const,hC]
    · rw [lift_ratio,lift_ratio]
      let uf : Rˣ := hf.unit
      let ug : Rˣ := hg.unit
      have hu : (uf : R)=f (X D 0) := hf.unit_spec
      have hv : (ug : R)=g (X D 0) := hg.unit_spec
      change f (X D 1)*(↑(uf⁻¹) : R)=g (X D 1)*(↑(ug⁻¹) : R)
      apply hg.mul_right_cancel
      calc
        (f (X D 1)*(↑(uf⁻¹) : R))*g (X D 0) =
            (k : R)*f (X D 1) := by
          rw [h₀,← hu]
          calc
            _ = (k : R)*f (X D 1)*((↑(uf⁻¹) : R)*(uf : R)) := by ring
            _ = _ := by rw [Units.inv_mul,mul_one]
        _ = g (X D 1) := h₁.symm
        _ = (g (X D 1)*(↑(ug⁻¹) : R))*g (X D 0) := by
          rw [← hv,mul_assoc,Units.inv_mul,mul_one]
  exact congrArg (fun z => Spec.map (CommRingCat.ofHom z)≫standardBinaryChartArrow D 0) h

end EPIPaperI.CobleSecondBlowupChart
