import EPIPaperISexticOriginalCobleGammaSexticFrameTransition
import EPIProjPoweredDenominatorSection
import EPIActualSignedPositivePulledGlobalPowerFrame
import EPIPaperISexticOriginalCobleGammaEulerNativeAxisPoleDehom

/-! The genuine binary finite Z chart sees the original plane
coordinate form A as y², and its actual O(6d) section as
(y²)^d in the SAME signed finite chart frame. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CobleSecondBlowupChart
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite Scheme.Modules
open EPI.ProjHomogeneousSectionFrame EPI.ProjNegativeHomogeneousMultiplication
open EPI.ProjSignedHomogeneousShift EPI.ActualOpenModuleFrame EPI.ActualNativeSectionSubopenFrame
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]
private abbrev G := grade K
private abbrev Z := coordZ K
private abbrev V := Proj.basicOpen (G K) (Z K)
private abbrev A := forms K (0 : Fin 3)

def originalCobleGammaFormA_Z_degreeZero : standardBinaryChartRing K 1 :=
  Away.mk (G K) (coordZ_grade K) 6 (A K)
    (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using forms_grade K (0 : Fin 3))

abbrev originalCobleGammaFormA_Z_section : Γ(Proj (G K),V K) :=
  Proj.awayToSection (G K) (Z K) (originalCobleGammaFormA_Z_degreeZero K)

theorem original_coble_Gamma_formA_Z_degreeZero_is_square :
    standardBinaryDehom K 1 (originalCobleGammaFormA_Z_degreeZero K) = (Polynomial.X : K[X])^2 := by
  let E := standardBinaryDehomEval K 1
  have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (forms_grade K (0 : Fin 3))).aeval_awayXRatio (1 : Fin 2)
  have hL := RingHom.congr_fun (standardBinaryDehom_comp_normalize K 1) (A K)
  have h₀ : standardBinaryDehom K 1 (originalCobleGammaFormA_Z_degreeZero K) = E (A K) :=
    (congrArg (standardBinaryDehom K 1) h).symm.trans hL
  let x := standardBinaryDehomCoordinates K 1
  have hx : E (coordX K) = Polynomial.X :=
    (MvPolynomial.eval₂Hom_X' Polynomial.C x 0).trans (ite_eq_right (by decide))
  have hz : E (coordZ K) = 1 :=
    (MvPolynomial.eval₂Hom_X' Polynomial.C x 1).trans (ite_eq_left rfl)
  exact h₀.trans (by change E (formA K) = _; unfold formA; rw [map_mul,map_pow,map_pow,hx,hz,one_pow,mul_one])

theorem original_coble_Gamma_formA_power_signed_finite_frame (d : ℕ) :
    let M := Proj.twistingSheaf (G K) ((6*d : ℕ) : ℤ)
    let e := signedNativeChartFrame (G K) (coordZ_grade K) (V K) le_rfl ((6*d : ℕ) : ℤ)
    originalCobleSexticSourcePowerFrame K 0 d (V K) =
      (originalCobleGammaFormA_Z_section K)^d • ambientCompatibleFrameSection M (V K) e := by
  let U := V K
  let M := Proj.twistingSheaf (G K) ((6*d : ℕ) : ℤ)
  let e := signedNativeChartFrame (G K) (coordZ_grade K) U le_rfl ((6*d : ℕ) : ℤ)
  have hf : (Z K)^6 ∈ G K 6 := by simpa using SetLike.pow_mem_graded 6 (coordZ_grade K)
  have hU : U ≤ Proj.basicOpen (G K) ((Z K)^6) :=
    fun x hx hn => hx (x.isPrime.mem_of_pow_mem 6 hn)
  let c := (Proj (G K)).presheaf.map (homOfLE hU).op
    (Proj.awayToSection (G K) ((Z K)^6) (Away.mk (G K) hf 1 (A K)
      (by simpa only [one_nsmul] using forms_grade K (0 : Fin 3))))
  have hC : c = originalCobleGammaFormA_Z_section K := by
    have h := actual_powered_denominator_section (G K) (coordZ_grade K) hf (forms_grade K (0 : Fin 3)) U hU le_rfl
    refine h.trans ?_
    rw [show (homOfLE (le_rfl : U≤U) : U ⟶ U) = 𝟙 U from Subsingleton.elim _ _,op_id]
    change (Proj (G K)).presheaf.map (𝟙 (op U)) (originalCobleGammaFormA_Z_section K) =
      originalCobleGammaFormA_Z_section K
    exact ConcreteCategory.congr_hom ((Proj (G K)).presheaf.map_id (op U))
      (originalCobleGammaFormA_Z_section K)
  have h₁ : originalCobleSexticSourcePowerFrame K 0 d U =
      c^d • homogeneousFrame (G K) (((Z K)^6)^d) (homogeneousPower_degree (G K) hf d) U :=
    homogeneousPower_frame_transition (G K) hf (forms_grade K (0 : Fin 3)) d U hU
  have h₂ : ambientCompatibleFrameSection M U e =
      homogeneousFrame (G K) (((Z K)^6)^d) (homogeneousPower_degree (G K) hf d) U := by
    have hFrame : ambientCompatibleFrameSection M U e =
        Proj.twistingSheaf.epiThinChartGenerator ((6*d : ℕ) : ℤ) (Z K) (coordZ_grade K) U le_rfl := by
      change ambientCompatibleFrameSection M U (signedNativeChartFrame (G K) (coordZ_grade K) U le_rfl ((6*d : ℕ) : ℤ)) = _
      unfold signedNativeChartFrame
      exact actual_section_frame_ambient_value _ _ _ _
    exact hFrame.trans ((Proj.epiThinChartGenerator_nat_eq_toTwistingSheaf (6*d) (Z K) (coordZ_grade K) U le_rfl).trans
      (congrArg (Proj.toTwistingSheaf (G K) (rfl : ((6*d : ℕ):ℤ)=((6*d : ℕ):ℤ)) U)
        (Subtype.ext (pow_mul (Z K) 6 d))))
  exact h₁.trans (congrArg₂ (· • ·) (congrArg (·^d) hC) h₂.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
