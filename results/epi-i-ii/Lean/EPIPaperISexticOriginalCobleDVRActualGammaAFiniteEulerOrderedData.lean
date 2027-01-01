import EPIPaperISexticOriginalCobleDVRActualGammaAChosenEulerSecondPairs
import EPIPaperISexticOriginalCobleDVRSecondWOrderedBinaryReadback

/-! Thin ordered actual finite pair on the same original Gamma_A frame.
Keep the literal native t,s and the ordered native binary isomorphism;
the pullback/gluing geometry is handled separately to avoid unfolding
all native charts in one proof. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees HomogeneousLocalization BiranII EPIPaperI.CobleSecondBlowupChart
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
private abbrev U (A : D K) := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K (v K) (C K).t (f K A)
private abbrev l (A : D K) : B K →+* Localization.Away (f K A) := algebraMap _ _
private abbrev E (A : D K) := (originalCobleDVRCanonicalNativeGammaUnitSections K (v K) (C K).t (f K A)).hom.hom
private abbrev d := originalCobleDVRSelectedReesDenominator K (v K) (C K).t (1 : Plane K)
private abbrev τ := originalCobleDVRReesAwayCoeff K (v K) (d K) (MvPolynomial.C (PowerSeries.X : PowerSeries K))
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)

structure OriginalCobleDVRActualGammaAFiniteEulerOrderedData (A : D K) where
  t : actualReesIndex (I K A)
  s : actualReesIndex (I K A)
  ht : t.val=originalCobleDVRSecondAffineTau K (v K) (U K A)
  hs : s.val=E K A (l K A (A.α*A.g+A.b*τ K))
  R : OriginalCobleDVRSecondWOrderedBinaryReadback K (v K) (U K A) t s
  e : Spec (CommRingCat.of (SrcA K)) ≅
    Spec (CommRingCat.of (OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)))
  he : e.hom ≫ originalCobleDVRSecondCenterAffineChart K (v K) (U K A) =
    originalCobleGammaConormalAChart K

private theorem ordered_pair_eq_affine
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

theorem originalCobleDVRActualGammaAFiniteEulerOrderedData_nonempty (A : D K) :
    Nonempty (OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A) := by
  obtain ⟨r,_,hr,_,hG,_,e,he⟩ := originalCobleDVRActualGammaA_Euler_second_pairs_for_frame K A
  obtain ⟨t,s,ht,hs,⟨R⟩⟩ := ordered_pair_eq_affine K r (U K A) hr
    (E K A (l K A (A.α*A.g+A.b*τ K))) hG
  exact ⟨⟨t,s,ht,hs,R,e,he⟩⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
