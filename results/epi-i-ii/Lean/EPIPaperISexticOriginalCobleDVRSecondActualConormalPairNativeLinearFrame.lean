import EPIPaperISexticOriginalCobleDVRSecondActualConormalPairSectionBasis

/-! Package the existing actual native two-generator bijection as
a linear equivalence over the true Gamma chart structure ring.
No new conormal proof, module, coordinate or chosen basis. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
variable (r : OriginalCobleDVRSecondCentralPairIndex K v)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev W := originalCobleDVRSecondActualConormalPairChartOpen K v r
private abbrev A := Γ(G K,W K v r)
private abbrev M : (G K).Modules :=
  (Scheme.Modules.pullback (originalCobleDVRSecondCenterInclusion K v)).obj
    (originalCobleDVRSecondCenter K v).sheaf
private abbrev t : Γ(M K v,W K v r) :=
  originalCobleDVRSecondActualConormalTauPulledSection K v r
private abbrev g : Γ(M K v,W K v r) :=
  originalCobleDVRSecondActualConormalGPulledSection K v r

def originalCobleDVRSecondActualConormalPairNativeLinearMap :
    (A K v r × A K v r) →ₗ[A K v r] Γ(M K v,W K v r) where
  toFun a := a.1 • t K v r + a.2 • g K v r
  map_add' a b := by
    change (a.1+b.1) • t K v r+(a.2+b.2) • g K v r =
      (a.1 • t K v r+a.2 • g K v r)+(b.1 • t K v r+b.2 • g K v r)
    rw [add_smul,add_smul]
    ac_rfl
  map_smul' a b := by
    change (a*b.1) • t K v r+(a*b.2) • g K v r =
      a • (b.1 • t K v r+b.2 • g K v r)
    rw [mul_smul,mul_smul,smul_add]

/-- The actual local native conormal frame. The two generators are
the pullbacks of the original rows tau and g, and coefficients lie
in the actual structure ring of the original Gamma chart. -/
def originalCobleDVRSecondActualConormalPairNativeLinearFrame :
    (A K v r × A K v r) ≃ₗ[A K v r] Γ(M K v,W K v r) :=
  LinearEquiv.ofBijective
    (originalCobleDVRSecondActualConormalPairNativeLinearMap K v r)
    (original_Coble_DVR_second_actual_conormal_pair_section_basis K v r)

theorem original_Coble_DVR_second_actual_conormal_pair_native_linear_frame_read
    (a b : A K v r) :
    originalCobleDVRSecondActualConormalPairNativeLinearFrame K v r (a,b) =
      a • t K v r+b • g K v r := rfl

theorem original_Coble_DVR_second_actual_conormal_pair_native_linear_frame_generators :
    originalCobleDVRSecondActualConormalPairNativeLinearFrame K v r (1,0) = t K v r ∧
    originalCobleDVRSecondActualConormalPairNativeLinearFrame K v r (0,1) = g K v r := by
  constructor
  · rw [original_Coble_DVR_second_actual_conormal_pair_native_linear_frame_read,one_smul,zero_smul,add_zero]
  · rw [original_Coble_DVR_second_actual_conormal_pair_native_linear_frame_read,zero_smul,one_smul,zero_add]

end EPIPaperISexticProj.E0AlgebraicSpecialization
