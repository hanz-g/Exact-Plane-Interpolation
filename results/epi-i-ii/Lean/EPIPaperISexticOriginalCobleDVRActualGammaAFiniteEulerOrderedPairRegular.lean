import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerOrderedData

/-! The two fixed native rows recorded by Q are the actual chosen regular
pair, not merely some ordered native binary chart. Use the exact value
readbacks to transport its regularity from the same D frame. -/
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


private abbrev R (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev J (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V

private theorem actual_tau_regular_from_same_native_values
    (r : OriginalCobleDVRSecondCentralPairIndex K (v K))
    (W : (Y K).affineOpens) (h : r.U = W)
    (t s : actualReesIndex (J K W))
    (ht : t.val=originalCobleDVRSecondAffineTau K (v K) W)
    (hs : cast (congrArg (fun V : (Y K).affineOpens => (Γ(Y K,V.val) : Type u)) h) r.tg.val = s.val) :
    ∀ z : Γ(Y K,W.val), t.val*z ∈ Ideal.span (Set.singleton s.val) →
      z ∈ Ideal.span (Set.singleton s.val) := by
  subst W
  intro z hz
  have hT : t.val = r.tτ.val := ht.trans r.tau_eq.symm
  have hS : r.tg.val = s.val := hs
  rw [hT, ← hS] at hz
  rw [← hS]
  exact r.tau_regular z hz

theorem original_Coble_DVR_GammaA_ordered_native_tau_regular
    (A : D K) (Q : R K A) :
    ∀ z : Γ(Y K,(U K A).val), Q.t.val*z ∈ Ideal.span (Set.singleton Q.s.val) →
      z ∈ Ideal.span (Set.singleton Q.s.val) := by
  obtain ⟨r,_,hr,_,hG,_,_,_⟩ := originalCobleDVRActualGammaA_Euler_second_pairs_for_frame K A
  exact actual_tau_regular_from_same_native_values K r (U K A) hr Q.t Q.s Q.ht
    (hG.trans Q.hs.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
