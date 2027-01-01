import EPIPaperISexticOriginalCobleDVRSecondWLocalNativeEulerRow

/-! Prescribe the exact actual lift of a normalized coordinate row.
This preserves the true native index and its complete range; unlike
mere existence, it can be used directly in the original numerator
and denominator ratio readbacks. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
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
private abbrev j := originalCobleDVRSecondCenterAffineChart K v
private abbrev p := originalCobleDVRSecondGlobalWToGamma K v
private abbrev W₀ (U : (Y K v).affineOpens) :=
  (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U).isoPullback.hom
private abbrev V (U : (Y K v).affineOpens) (a b : D K v U) :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (D K v U))
    (MvPolynomial.C a*MvPolynomial.X (1 : Fin 2)+MvPolynomial.C b*MvPolynomial.X (0 : Fin 2))
private abbrev Z (i : Fin 2) := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) K) (MvPolynomial.X i)

set_option maxRecDepth 1600 in
def originalCobleWLocalNativeEulerRow_from_prescribed_index
    (U : (Y K v).affineOpens) (t s r : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s)
    (hI : I K v U = Ideal.span (insert t.val (Set.singleton s.val)))
    (P : pullback (j K v U) (p K v) ⟶ standardBinaryProj K)
    (E : standardBinaryProj (D K v U) ⟶ standardBinaryProj K) (hP : P=R.E.hom≫E)
    (i : Fin 2) (a b : D K v U) (a' b' : A K v U)
    (ha : Ideal.Quotient.mk (I K v U) a'=a) (hb : Ideal.Quotient.mk (I K v U) b'=b)
    (hr : r.val=a'*s.val+b'*t.val) (hE : E ⁻¹ᵁ Z K i=V K v U a b) :
    OriginalCobleWLocalNativeEulerRow K v U t s P i a b where
  left := a'
  right := b'
  index := r
  left_read := ha
  right_read := hb
  index_eq := hr
  range_eq := by
    let J := I K v U
    let F := W₀ K v U ≫ R.E.hom
    have hCov := nativeExceptionalFibreTwoCharts_covering J t s
      (actualRees_pair_opens_cover J t.val s.val hI.symm t.property.1 s.property.1)
    have hr' : r.val-(a'*s.val+b'*t.val)∈J^2 := by
      rw [hr,sub_self]
      exact (J^2).zero_mem
    have H := actual_native_exceptional_linear_row_range J t s r F hCov
      R.e₀ R.e₁ R.u₀ R.u₁ R.e₀C R.e₁C R.u₀C R.u₁C R.e₀X R.e₁X R.u₀X R.u₁X R.left_eq R.right_eq a' b' hr'
    have h₀ : W₀ K v U ≫ P=F≫E :=
      (congrArg (fun z => W₀ K v U ≫ z) hP).trans (Category.assoc _ _ _).symm
    have h₁ : (W₀ K v U ≫ P) ⁻¹ᵁ Z K i=F ⁻¹ᵁ V K v U a b :=
      (congrArg (fun z => z ⁻¹ᵁ Z K i) h₀).trans
        ((Scheme.Hom.comp_preimage _ _ _).trans (congrArg (fun H' => F ⁻¹ᵁ H') hE))
    exact H.trans ((congrArg₂ (fun x y : D K v U => F ⁻¹ᵁ V K v U x y) ha hb).trans h₁.symm)

theorem originalCobleWLocalNativeEulerRow_from_prescribed_index_read
    (U : (Y K v).affineOpens) (t s r : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s)
    (hI : I K v U = Ideal.span (insert t.val (Set.singleton s.val)))
    (P : pullback (j K v U) (p K v) ⟶ standardBinaryProj K)
    (E : standardBinaryProj (D K v U) ⟶ standardBinaryProj K) (hP : P=R.E.hom≫E)
    (i : Fin 2) (a b : D K v U) (a' b' : A K v U)
    (ha : Ideal.Quotient.mk (I K v U) a'=a) (hb : Ideal.Quotient.mk (I K v U) b'=b)
    (hr : r.val=a'*s.val+b'*t.val) (hE : E ⁻¹ᵁ Z K i=V K v U a b) :
    (originalCobleWLocalNativeEulerRow_from_prescribed_index K v U t s r R hI P E hP
      i a b a' b' ha hb hr hE).index=r := rfl
end EPIPaperISexticProj.E0AlgebraicSpecialization
