import EPIPaperISexticOriginalCobleDVRSecondNativeOneTwistRestriction
import EPIPaperISexticOriginalCobleDVRSecondActualFieldScalar
import EPIActualNativeHomScalar
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Exact K-linear extension restriction for the original native maps.
K acts via the checked original central and W coefficient maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeHomScalar
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev i := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K v d (d/6)
private abbrev Z := pullback (i K v)
private abbrev W := pullback (w K v)
private abbrev F := Z K v ⋙ W K v
private abbrev kX := originalActualGlobalFieldScalar K (originalCobleSecondFamilyToK K v)
private abbrev kZ := originalActualGlobalFieldScalar K (originalCobleSecondCentralToK K v)
private abbrev kW := originalActualGlobalFieldScalar K (originalCobleSecondWToK K v)
private abbrev Across (d t : ℕ) := A K v t ⟶ B K v d
private abbrev WAcross (d t : ℕ) := (F K v).obj (A K v t) ⟶ (F K v).obj (B K v d)

abbrev originalCobleExtensionHomModule (d t : ℕ) : Module K (Across K v d t) :=
  actualNativeHomModule (kX K v) (A K v t) (B K v d)

abbrev originalCobleExtensionWHomModule (d t : ℕ) : Module K (WAcross K v d t) :=
  actualNativeHomModule (kW K v) ((F K v).obj (A K v t)) ((F K v).obj (B K v d))

def originalCobleExtensionHomTauLinear (d t : ℕ) :
    letI := originalCobleExtensionHomModule K v d t
    Across K v d t →ₗ[K] Across K v d t :=
  actualNativeHomMultiplyLinear (kX K v) (originalCobleDVRSecondGlobalParameter K v)

def originalCobleExtensionHomWLinear (d t : ℕ) :
    letI := originalCobleExtensionHomModule K v d t
    letI := originalCobleExtensionWHomModule K v d t
    Across K v d t →ₗ[K] WAcross K v d t :=
  (actualNativeHomPullbackLinear (w K v)
    (M := (Z K v).obj (A K v t)) (N := (Z K v).obj (B K v d))
    (kZ K v) (kW K v) (originalCobleSecondW_field_scalar K v)).comp
  (actualNativeHomPullbackLinear (i K v) (M := A K v t) (N := B K v d)
    (kX K v) (kZ K v) (originalCobleSecondCentral_field_scalar K v))

theorem originalCobleExtensionHomWLinear_ker (d t : ℕ) :
    letI := originalCobleExtensionHomModule K v d t
    letI := originalCobleExtensionWHomModule K v d t
    (originalCobleExtensionHomWLinear K v d t).ker = (originalCobleExtensionHomTauLinear K v d t).range := by
  let _ := originalCobleExtensionHomModule K v d t
  let _ := originalCobleExtensionWHomModule K v d t
  ext a
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  exact originalCobleDVRSecond_actual_one_twist_restriction_kernel K v d t a

def originalCobleExtensionHomWQuotientLinear (d t : ℕ) :
    letI := originalCobleExtensionHomModule K v d t
    letI := originalCobleExtensionWHomModule K v d t
    (Across K v d t ⧸ (originalCobleExtensionHomTauLinear K v d t).range) →ₗ[K] WAcross K v d t := by
  let _ : Module K (Across K v d t) := originalCobleExtensionHomModule K v d t
  let _ : Module K (WAcross K v d t) := originalCobleExtensionWHomModule K v d t
  exact (originalCobleExtensionHomTauLinear K v d t).range.liftQ
    (originalCobleExtensionHomWLinear K v d t) (originalCobleExtensionHomWLinear_ker K v d t).ge

theorem originalCobleExtensionHomWQuotientLinear_injective (d t : ℕ) :
    letI := originalCobleExtensionHomModule K v d t
    letI := originalCobleExtensionWHomModule K v d t
    Function.Injective (originalCobleExtensionHomWQuotientLinear K v d t) := by
  let _ := originalCobleExtensionHomModule K v d t
  let _ := originalCobleExtensionWHomModule K v d t
  apply LinearMap.ker_eq_bot.mp
  change ((originalCobleExtensionHomTauLinear K v d t).range.liftQ
    (originalCobleExtensionHomWLinear K v d t) (originalCobleExtensionHomWLinear_ker K v d t).ge).ker = ⊥
  exact Submodule.ker_liftQ_eq_bot' _ _ (originalCobleExtensionHomWLinear_ker K v d t).symm

theorem originalCobleExtensionHomWQuotientLinear_on_representative (d t : ℕ) (a : Across K v d t) :
    letI := originalCobleExtensionHomModule K v d t
    letI := originalCobleExtensionWHomModule K v d t
    originalCobleExtensionHomWQuotientLinear K v d t (Submodule.Quotient.mk a) =
      (W K v).map ((Z K v).map a) := by
  let _ : Module K (Across K v d t) := originalCobleExtensionHomModule K v d t
  let _ : Module K (WAcross K v d t) := originalCobleExtensionWHomModule K v d t
  change ((originalCobleExtensionHomTauLinear K v d t).range.liftQ
    (originalCobleExtensionHomWLinear K v d t) (originalCobleExtensionHomWLinear_ker K v d t).ge)
      (Submodule.Quotient.mk a) = (originalCobleExtensionHomWLinear K v d t) a
  exact Submodule.liftQ_apply _ _ a

end EPIPaperISexticProj.E0AlgebraicSpecialization
