import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalPairSource
import EPIPaperISexticOriginalCobleDVRSecondWOrderedBinaryReadback
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory EPIOneMarkedRees HomogeneousLocalization BiranII
open EPIPaperI.CobleSecondBlowupChart
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev B := originalCobleActualGammaAFiniteEulerRing K (C K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev f (A : D K) := A.α*A.y
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev l (A : D K) : B K →+* Localization.Away (f K A) := algebraMap _ _
private abbrev E (A : D K) := (originalCobleDVRCanonicalNativeGammaUnitSections K (v K) (C K).t (f K A)).hom.hom
private abbrev S (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
private abbrev d := originalCobleDVRSelectedReesDenominator K (v K) (C K).t (1 : Plane K)
private abbrev τ := originalCobleDVRReesAwayCoeff K (v K) (d K) (MvPolynomial.C (PowerSeries.X : PowerSeries K))
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev g (A : D K) := A.α*A.g+A.b*τ K
private abbrev gInf (A : D K) := A.y^4*g K A+A.y^2*τ K

private theorem reciprocal_ordered_pair_eq_affine
    (r : OriginalCobleDVRSecondCentralPairIndex K (v K)) (W : (Y K).affineOpens)
    (h : r.U=W) (G : Γ(Y K,W.val))
    (hG : cast (congrArg (fun V : (Y K).affineOpens => (Γ(Y K,V.val) : Type u)) h) r.tg.val=G) :
    ∃ t s : actualReesIndex ((originalCobleDVRSecondCenter K (v K)).ideal W),
      t.val=originalCobleDVRSecondAffineTau K (v K) W ∧ s.val=G ∧
      Nonempty (OriginalCobleDVRSecondWOrderedBinaryReadback K (v K) W t s) := by
  subst W
  exact ⟨r.tτ,r.tg,r.tau_eq,hG,
    originalCobleDVRSecondGlobalW_ordered_binary_original_chart K (v K) r.U r.domain r.tτ r.tg
      r.pair r.g_regular r.tau_regular⟩


theorem originalCobleDVRActualGammaA_reciprocal_raw_ordered
    (A : D K) :
    ∃ t s : actualReesIndex (I K A),
      t.val=originalCobleDVRSecondAffineTau K (v K) (U K A) ∧ s.val=S K A (gInf K A) ∧
      Nonempty (OriginalCobleDVRSecondWOrderedBinaryReadback K (v K) (U K A) t s) := by
  obtain ⟨r,hr,hG⟩ := originalCobleDVRActualGammaA_reciprocal_pair_source K A
  exact reciprocal_ordered_pair_eq_affine K r (U K A) hr (S K A (gInf K A)) hG

end EPIPaperISexticProj.E0AlgebraicSpecialization
