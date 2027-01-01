import EPIPaperICobleNativeExceptionalLinearRowChartPreimage

/-! The whole actual exceptional fibre row support is identified using
both native ordered polynomial chart arrows, not merely the dense
tau-chart. The comparison is valid for any true native lifts modulo
the same centre square. -/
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

theorem actual_native_exceptional_linear_row_range
    (F : NativeExceptionalFibre I ⟶ standardBinaryProj (D I))
    (hCov : Set.range (n I t) ∪ Set.range (n I s) = Set.univ)
    (e₀ : N I t ≃+* (D I)[X]) (e₁ : N I s ≃+* (D I)[X])
    (u₀ : standardBinaryChartRing (D I) 0 ≃+* (D I)[X])
    (u₁ : standardBinaryChartRing (D I) 1 ≃+* (D I)[X])
    (he₀ : ∀ c : D I, e₀ (nativeExceptionalChartBase I t c)=Polynomial.C c)
    (he₁ : ∀ c : D I, e₁ (nativeExceptionalChartBase I s c)=Polynomial.C c)
    (hu₀ : ∀ c : D I, u₀ (algebraMap (D I) (standardBinaryChartRing (D I) 0) c)=Polynomial.C c)
    (hu₁ : ∀ c : D I, u₁ (algebraMap (D I) (standardBinaryChartRing (D I) 1) c)=Polynomial.C c)
    (he₀X : e₀ (nativeExceptionalChartQuotient I t (reesChartRatio I t s))=Polynomial.X)
    (he₁X : e₁ (nativeExceptionalChartQuotient I s (reesChartRatio I s t))=Polynomial.X)
    (hu₀X : u₀ (TauCeti.MvPolynomial.awayXRatio (R := D I) 0 1)=Polynomial.X)
    (hu₁X : u₁ (TauCeti.MvPolynomial.awayXRatio (R := D I) 1 0)=Polynomial.X)
    (hF₀ : n I t ≫ F = (exceptionalBinaryChartIso e₀ u₀).hom ≫ standardBinaryChartArrow (D I) 0)
    (hF₁ : n I s ≫ F = (exceptionalBinaryChartIso e₁ u₁).hom ≫ standardBinaryChartArrow (D I) 1)
    (a b : A) (hr : r.val-(a*s.val+b*t.val)∈I^2) :
    @Scheme.Hom.opensRange _ _ (n I r) (nativeExceptionalFibreChart_openImmersion I r) =
      F ⁻¹ᵁ V I 0 1 a b := by
  let U := @Scheme.Hom.opensRange _ _ (n I r) (nativeExceptionalFibreChart_openImmersion I r)
  let H := V I 0 1 a b
  have h₀ := actual_native_exceptional_linear_row_preimage_on_chart I t s r F 0 1 e₀ u₀
    he₀ hu₀ he₀X hu₀X hF₀ a b hr
  have hr' : r.val-(b*t.val+a*s.val)∈I^2 := by simpa only [add_comm] using hr
  have h₁ := actual_native_exceptional_linear_row_preimage_on_chart I s t r F 1 0 e₁ u₁
    he₁ hu₁ he₁X hu₁X hF₁ b a hr'
  have hH : H=V I 1 0 b a := congrArg (Proj.basicOpen (G I)) (add_comm _ _)
  have ht : n I t ⁻¹ᵁ U = n I t ⁻¹ᵁ (F ⁻¹ᵁ H) :=
    (nativeExceptionalFibreChart_preimage_other_isRatio I t r).trans
      (h₀.symm.trans (Scheme.Hom.comp_preimage _ _ _))
  have hs : n I s ⁻¹ᵁ U = n I s ⁻¹ᵁ (F ⁻¹ᵁ H) :=
    (nativeExceptionalFibreChart_preimage_other_isRatio I s r).trans
      (h₁.symm.trans ((congrArg (fun Z => (n I s ≫ F) ⁻¹ᵁ Z) hH.symm).trans
        (Scheme.Hom.comp_preimage _ _ _)))
  change U = F ⁻¹ᵁ H
  apply TopologicalSpace.Opens.ext
  ext x
  have hx : x ∈ Set.range (n I t) ∪ Set.range (n I s) :=
    (congrArg (fun S => x∈S) hCov).mpr (Set.mem_univ _)
  rcases hx with ⟨z,rfl⟩ | ⟨z,rfl⟩
  · exact Iff.of_eq (congrArg (fun Z => z∈Z) ht)
  · exact Iff.of_eq (congrArg (fun Z => z∈Z) hs)

end EPIPaperI.CobleSecondBlowupChart
