import EPIPaperISexticOriginalCobleGammaEulerAxisDenominators
import EPIPaperISexticOriginalCobleDVRSecondCenterAffineChart

/-! The denominator units and scale on the actual affine quotient of the
original second centre, pulled through its very own map to original Γ
and the original binary normalization. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev S := Proj (grade K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U

abbrev originalCobleDVRSecondAxisNativeToBinary
    (U : (Y K v).affineOpens) : Spec (CommRingCat.of (D K v U)) ⟶ S K :=
  originalCobleDVRSecondCenterAffineChart K v U ≫ (originalCobleStrictTransformIsoSource K).hom

def originalCobleDVRSecondAxisNativeRead
    (U : (Y K v).affineOpens) (V : (S K).Opens)
    (hV : ⊤ ≤ (originalCobleDVRSecondAxisNativeToBinary K v U) ⁻¹ᵁ V) :
    Γ(S K,V) →+* D K v U :=
  ((Scheme.ΓSpecIso (CommRingCat.of (D K v U))).hom.hom).comp
    (((originalCobleDVRSecondAxisNativeToBinary K v U).appLE V ⊤ hV).hom)

theorem originalCobleDVRSecondAxisNativeScale_exists
    (U : (Y K v).affineOpens) (V : (S K).Opens)
    (hV : ⊤ ≤ (originalCobleDVRSecondAxisNativeToBinary K v U) ⁻¹ᵁ V)
    (k : Fin 2) (i : Fin 3) (hX : V ≤ Proj.basicOpen (grade K) (MvPolynomial.X k))
    (hF : V ≤ Proj.basicOpen (grade K) (forms K i))
    (hP : V ≤ Proj.basicOpen (grade K) (originalCobleGammaBranchPolynomialHomogeneous K)) :
    let f := originalCobleDVRSecondAxisNativeRead K v U V hV
    let p := f (originalCobleGammaBinaryHomogeneousCoeff K k 20
      (originalCobleGammaBranchPolynomialHomogeneous K)
      (originalCobleGammaBranchPolynomialHomogeneous_grade K) V hX)
    let b := f (originalCobleGammaBinaryHomogeneousCoeff K k 6 (forms K i) (forms_grade K i) V hX)
    ∃ a : (D K v U)ˣ,
      (a : D K v U)*p^2=b^6 ∧
      ∃ s : (D K v U)ˣ,
        (s : D K v U) =
          f (originalCobleGammaEulerPoleValue K k 0 V hX) *
          f (originalCobleGammaEulerPoleValue K k 1 V hX) *
          f (originalCobleGammaEulerPoleValue K k 2 V hX) := by
  let f := originalCobleDVRSecondAxisNativeRead K v U V hV
  let P := originalCobleGammaBinaryHomogeneousCoeff K k 20
    (originalCobleGammaBranchPolynomialHomogeneous K)
    (originalCobleGammaBranchPolynomialHomogeneous_grade K) V hX
  let B := originalCobleGammaBinaryHomogeneousCoeff K k 6 (forms K i) (forms_grade K i) V hX
  let p := f P
  let b := f B
  obtain ⟨hb₀,hp₀⟩ := originalCobleGammaBinaryAxisCoefficients_units K k i V hX hF hP
  have hb : IsUnit b := hb₀.map f
  have hp : IsUnit p := hp₀.map f
  let a : (D K v U)ˣ := hb.unit^6*(hp.unit^2)⁻¹
  have ha : (a : D K v U)*p^2=b^6 := by
    change ((hb.unit^6*(hp.unit^2)⁻¹ : (D K v U)ˣ) : D K v U)*p^2=b^6
    rw [Units.val_mul,Units.val_pow_eq_pow_val,hb.unit_spec]
    have h : ((hp.unit^2 : (D K v U)ˣ) : D K v U)=p^2 :=
      (Units.val_pow_eq_pow_val _ _).trans (congrArg (fun z : D K v U => z^2) hp.unit_spec)
    rw [← h,mul_assoc,Units.inv_mul,mul_one]
  have h₀ := (originalCobleGammaEulerPoleValue_isUnit K k 0 V hX hP).map f
  have h₁ := (originalCobleGammaEulerPoleValue_isUnit K k 1 V hX hP).map f
  have h₂ := (originalCobleGammaEulerPoleValue_isUnit K k 2 V hX hP).map f
  let hs := (h₀.mul h₁).mul h₂
  exact ⟨a,ha,hs.unit,hs.unit_spec⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
