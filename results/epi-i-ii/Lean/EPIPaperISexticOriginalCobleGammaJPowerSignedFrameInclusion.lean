import EPIPaperISexticOriginalCobleGammaJPowerNegativeTwist

/-! The literal signed degree-one native generator of O(-20t)
is sent by the actual chosen same-inclusion binary J^t comparison
to the genuine included local scalar (P20/f^20)^t. No scalar choice. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open AlgebraicGeometry.Scheme.Modules
open EPI.ProjHomogeneousSectionFrame EPI.ProjNegativeHomogeneousMultiplication
open EPI.ProjSignedHomogeneousShift Proj.twistingSheaf
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev J := originalCobleGammaBinaryOldIdeal K
private abbrev P := originalCobleGammaBranchPolynomialHomogeneous K
private abbrev X := Proj (grade K)

omit [CharZero K] [IsAlgClosed K] in
private theorem native_signed_inverse_frame (f : Poly K) (hf : f ∈ grade K 1)
    (V : (X K).Opens) (hV : V ≤ Proj.basicOpen (grade K) f) (D : ℕ)
    (hD : f^D ∈ grade K D) (h : V ≤ Proj.basicOpen (grade K) (f^D)) :
    epiThinChartGenerator (-((D : ℕ) : ℤ)) f hf V hV =
      inverseHomogeneousFrame (grade K) (f^D) hD h := by
  apply Proj.twistingSheaf.ext
  intro x
  rw [epiThinChartGenerator_apply]
  have hh : (inverseHomogeneousFrame (grade K) (f^D) hD h).val x =
      Localization.mk (1 : Poly K) ⟨f^D,h x.property⟩ := rfl
  rw [hh]
  simp

theorem original_Coble_binary_J_power_signed_frame_inclusion
    (t : ℕ) (V : (X K).Opens) (f : Poly K) (hf : f ∈ grade K 1)
    (hV : V ≤ Proj.basicOpen (grade K) f)
    (e : Proj.twistingSheaf (grade K) (-((20*t : ℕ) : ℤ)) ≅ ((J K)^t).sheaf)
    (he : e.hom ≫ ((J K)^t).sheafι = originalCobleGammaP20PowerToStructure K t) :
    ((J K)^t).sheafι.app V (e.hom.app V
      (epiThinChartGenerator (-((20*t : ℕ) : ℤ)) f hf V hV)) =
        (originalCobleGammaJDegreeOneCoeff K V f hf hV)^t := by
  let T := 20*t
  have hP : (P K)^t ∈ grade K T := by
    have h : (P K)^t ∈ grade K (t • (20 : ℕ)) :=
      SetLike.pow_mem_graded t (originalCobleGammaBranchPolynomialHomogeneous_grade K)
    change (P K)^t ∈ grade K (20*t)
    exact ((Nat.nsmul_eq_mul t 20).trans (Nat.mul_comm t 20)) ▸ h
  have hD : f^T ∈ grade K T := by
    simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using SetLike.pow_mem_graded T hf
  have hF : V ≤ Proj.basicOpen (grade K) (f^T) :=
    fun x hx hn => hV hx (x.isPrime.mem_of_pow_mem T hn)
  let s := epiThinChartGenerator (-((T : ℕ) : ℤ)) f hf V hV
  have hs : s = inverseHomogeneousFrame (grade K) (f^T) hD hF :=
    native_signed_inverse_frame K f hf V hV T hD hF
  have he' := congrArg (fun m : Proj.twistingSheaf (grade K) (-((T : ℕ) : ℤ)) ⟶
    SheafOfModules.unit (X K).ringCatSheaf => m.app V s) he
  change ((J K)^t).sheafι.app V (e.hom.app V s) =
    (originalCobleGammaP20PowerToStructure K t).app V s at he'
  refine he'.trans ?_
  change (negativeHomogeneousMultiplication (grade K) ((P K)^t) hP).app V s = _
  rw [hs]
  exact (negativeHomogeneousMultiplication_on_inverse_frame (grade K) hD hF ((P K)^t) hP).trans
    ((actual_powered_denominator_section (grade K) hf hD hP V hF hV).trans
      (signedHomogeneousChartCoeff_pow (grade K) (P K)
        (originalCobleGammaBranchPolynomialHomogeneous_grade K) hf V hV t hP))

end EPIPaperISexticProj.E0AlgebraicSpecialization
