import EPIPaperICobleStandardBinaryLinearFormChartPreimage
import EPIPaperICobleSecondNativeExceptionalBinaryReadback
import EPIPaperISexticOriginalCobleDVRSecondActualWConormalRatioTransition

/-! On either true polynomial native exceptional chart, the pullback of
the binary linear row is the principal open of the literal original
native Rees ratio, even when the lifts agree only modulo I². -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory BiranII
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {A : Type u} [CommRing A] (I : Ideal A) (t s r : actualReesIndex I)
private abbrev D := A ⧸ I
private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 2) (D I)
private abbrev q := Ideal.Quotient.mk I
private abbrev N (a : actualReesIndex I) := nativeExceptionalChartRing I a
private abbrev n (a : actualReesIndex I) := nativeExceptionalFibreChart I a
private abbrev V (i j : Fin 2) (a b : A) :=
  Proj.basicOpen (G I) (MvPolynomial.C (q I a)*MvPolynomial.X j+MvPolynomial.C (q I b)*MvPolynomial.X i)

theorem actual_native_exceptional_linear_row_preimage_on_chart
    (F : NativeExceptionalFibre I ⟶ standardBinaryProj (D I)) (i j : Fin 2)
    (e : N I t ≃+* (D I)[X]) (u₀ : standardBinaryChartRing (D I) i ≃+* (D I)[X])
    (he : ∀ c : D I, e (nativeExceptionalChartBase I t c)=Polynomial.C c)
    (hu : ∀ c : D I, u₀ (algebraMap (D I) (standardBinaryChartRing (D I) i) c)=Polynomial.C c)
    (heX : e (nativeExceptionalChartQuotient I t (reesChartRatio I t s))=Polynomial.X)
    (huX : u₀ (TauCeti.MvPolynomial.awayXRatio (R := D I) i j)=Polynomial.X)
    (hF : n I t ≫ F = (exceptionalBinaryChartIso e u₀).hom ≫ standardBinaryChartArrow (D I) i)
    (a b : A) (hr : r.val-(a*s.val+b*t.val)∈I^2) :
    (n I t ≫ F) ⁻¹ᵁ V I i j a b =
      PrimeSpectrum.basicOpen (nativeExceptionalChartQuotient I t (reesChartRatio I t r)) := by
  let z : standardBinaryChartRing (D I) i :=
    algebraMap (D I) _ (q I a) * TauCeti.MvPolynomial.awayXRatio (R := D I) i j +
      algebraMap (D I) _ (q I b)
  let k : standardBinaryChartRing (D I) i →+* N I t := e.symm.toRingHom.comp u₀.toRingHom
  let E := (exceptionalBinaryChartIso e u₀).hom
  have hE : E = Spec.map (CommRingCat.ofHom k) := by
    change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom u₀.toRingHom) = _
    exact (Spec.map_comp (CommRingCat.ofHom u₀.toRingHom) (CommRingCat.ofHom e.symm.toRingHom)).symm
  have hNative := nativeExceptional_ratio_changes_by_conormal_affine_transition I t s r a b hr
  have hz : u₀ z = e (nativeExceptionalChartQuotient I t (reesChartRatio I t r)) := by
    change u₀ (algebraMap (D I) _ (q I a) * TauCeti.MvPolynomial.awayXRatio (R := D I) i j +
      algebraMap (D I) _ (q I b)) = _
    rw [hNative]
    simp only [map_add,map_mul,he,hu,heX,huX]
  have hk : k z = nativeExceptionalChartQuotient I t (reesChartRatio I t r) :=
    (congrArg e.symm hz).trans (e.symm_apply_apply _)
  let L := V I i j a b
  let Z : (Spec (CommRingCat.of (standardBinaryChartRing (D I) i))).Opens := PrimeSpectrum.basicOpen z
  let U : (Spec (CommRingCat.of (N I t))).Opens := PrimeSpectrum.basicOpen (k z)
  let B : (Spec (CommRingCat.of (N I t))).Opens :=
    PrimeSpectrum.basicOpen (nativeExceptionalChartQuotient I t (reesChartRatio I t r))
  let g : CommRingCat.of (standardBinaryChartRing (D I) i) ⟶ CommRingCat.of (N I t) :=
    CommRingCat.ofHom k
  have h₁ : (n I t ≫ F) ⁻¹ᵁ L = (E ≫ standardBinaryChartArrow (D I) i) ⁻¹ᵁ L :=
    congrArg (fun f => f ⁻¹ᵁ L) hF
  have h₂ : (E ≫ standardBinaryChartArrow (D I) i) ⁻¹ᵁ L =
      E ⁻¹ᵁ (standardBinaryChartArrow (D I) i ⁻¹ᵁ L) := Scheme.Hom.comp_preimage _ _ _
  have h₃ : E ⁻¹ᵁ (standardBinaryChartArrow (D I) i ⁻¹ᵁ L) = E ⁻¹ᵁ Z :=
    congrArg (fun H => E ⁻¹ᵁ H)
      (actual_standard_binary_linear_form_chart_preimage (D I) i j (q I a) (q I b))
  have h₄ : E ⁻¹ᵁ Z = (Spec.map g) ⁻¹ᵁ Z := congrArg (fun f => f ⁻¹ᵁ Z) hE
  have h₅ : (Spec.map g) ⁻¹ᵁ Z = U := SpecMap_preimage_basicOpen g z
  have h₆ : U = B := congrArg PrimeSpectrum.basicOpen hk
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans h₆))))


end EPIPaperI.CobleSecondBlowupChart
