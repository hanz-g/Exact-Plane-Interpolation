import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerOrderedPairExact
import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCommonDefsTau

/-! The exact chosen finite Euler Q is a pair index of the original
global second blow-up, with its own U and τ,g indices, not a merely
isomorphic existential chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev U (A : D K) : (Y K).affineOpens := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A

private theorem actual_Q_affine_domain (A : D K) :
    IsDomain Γ(originalCobleDVRFirstGlued K (v K),(U K A).val) := by
  obtain ⟨r,_,hr,_,_,_,_,_⟩ := originalCobleDVRActualGammaA_Euler_second_pairs_for_frame K A
  exact Eq.mp (congrArg (fun V : (Y K).affineOpens => IsDomain Γ(Y K,V.val)) hr) r.domain

def originalCobleDVRActualGammaAFiniteCentralPair (A : D K) (Q : Q₀ K A) :
    OriginalCobleDVRSecondCentralPairIndex K (v K) :=
  let h := original_Coble_DVR_GammaA_ordered_native_pair_exact K A Q
  { U := U K A
    tτ := Q.t
    tg := Q.s
    domain := actual_Q_affine_domain K A
    tau_eq := Q.ht
    pair := h.1
    g_regular := h.2.1
    tau_regular := h.2.2 }

theorem originalCobleDVRActualGammaAFiniteCentralPair_ambient_g_arrow (A : D K) (Q : Q₀ K A) :
    originalCobleDVRSecondAmbientPairChart K (v K)
      (Sum.inr (originalCobleDVRActualGammaAFiniteCentralPair K A Q,true)) =
      originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K A) Q.s := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
