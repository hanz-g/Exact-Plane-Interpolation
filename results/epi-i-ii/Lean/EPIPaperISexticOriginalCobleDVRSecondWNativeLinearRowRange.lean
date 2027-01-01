import EPIPaperICobleNativeExceptionalLinearRowRange
import EPIPaperICobleNativeLinearRowExistence
import EPIPaperISexticOriginalCobleDVRSecondWOrderedBinaryReadback

/-! For the actual original second family, use the ordered native
polynomial pair already giving its actual local W binary comparison.
Every nonzero quotient coefficient pair defines a genuine native
degree-one Rees chart, whose support is precisely the binary linear
form pulled back by the very same local ordered comparison. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev A (U : (Y K v).affineOpens) := Γ(Y K v,U.val)
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev W₀ (U : (Y K v).affineOpens) :=
  (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U).isoPullback.hom
private abbrev V (U : (Y K v).affineOpens) (a b : D K v U) :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (D K v U))
    (MvPolynomial.C a*MvPolynomial.X (1 : Fin 2)+MvPolynomial.C b*MvPolynomial.X (0 : Fin 2))

set_option maxRecDepth 1600 in
theorem original_Coble_W_native_linear_row_range_exists
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s)
    (hI : I K v U = Ideal.span (insert t.val (Set.singleton s.val)))
    (ht : ∀ z : A K v U, s.val*z ∈ Ideal.span (Set.singleton t.val) → z ∈ Ideal.span (Set.singleton t.val))
    (hs : ∀ z : A K v U, t.val*z ∈ Ideal.span (Set.singleton s.val) → z ∈ Ideal.span (Set.singleton s.val))
    (a b : D K v U) (hn : a ≠ 0 ∨ b ≠ 0) :
    ∃ (a' b' : A K v U) (r : actualReesIndex (I K v U)),
      Ideal.Quotient.mk (I K v U) a'=a ∧ Ideal.Quotient.mk (I K v U) b'=b ∧
      r.val=a'*s.val+b'*t.val ∧
      @Scheme.Hom.opensRange _ _ (nativeExceptionalFibreChart (I K v U) r)
        (nativeExceptionalFibreChart_openImmersion (I K v U) r) =
      (W₀ K v U ≫ R.E.hom) ⁻¹ᵁ V K v U a b := by
  let J := I K v U
  let F := W₀ K v U ≫ R.E.hom
  obtain ⟨a',b',r,ha,hb,hr⟩ :=
    exists_actual_native_linear_row_of_quotient_coefficients J t s a b ht hs hn
  have hCov := nativeExceptionalFibreTwoCharts_covering J t s
    (actualRees_pair_opens_cover J t.val s.val hI.symm t.property.1 s.property.1)
  have hu₀X : R.u₀ (TauCeti.MvPolynomial.awayXRatio (R := D K v U) 0 1) = Polynomial.X :=
    R.u₀X
  have hu₁X : R.u₁ (TauCeti.MvPolynomial.awayXRatio (R := D K v U) 1 0) = Polynomial.X :=
    R.u₁X
  have hr' : r.val-(a'*s.val+b'*t.val)∈J^2 := by
    rw [hr,sub_self]
    exact (J^2).zero_mem
  have H := actual_native_exceptional_linear_row_range J t s r F hCov
    R.e₀ R.e₁ R.u₀ R.u₁ R.e₀C R.e₁C R.u₀C R.u₁C R.e₀X R.e₁X hu₀X hu₁X R.left_eq R.right_eq a' b' hr'
  refine ⟨a',b',r,ha,hb,hr,?_⟩
  exact H.trans (congrArg₂ (fun x y : D K v U => F ⁻¹ᵁ V K v U x y) ha hb)

end EPIPaperISexticProj.E0AlgebraicSpecialization
