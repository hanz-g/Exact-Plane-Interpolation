import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalEulerOrderedData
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

private abbrev J (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V

private theorem actual_reciprocal_pair_from_same_values
    (r : OriginalCobleDVRSecondCentralPairIndex K (v K))
    (W : (Y K).affineOpens) (h : r.U = W)
    (t s : actualReesIndex (J K W))
    (ht : t.val=originalCobleDVRSecondAffineTau K (v K) W)
    (hs : cast (congrArg (fun V : (Y K).affineOpens => (Γ(Y K,V.val) : Type u)) h) r.tg.val = s.val) :
    J K W = Ideal.span (insert t.val (Set.singleton s.val)) ∧
    (∀ z : Γ(Y K,W.val), s.val*z ∈ Ideal.span (Set.singleton t.val) →
      z ∈ Ideal.span (Set.singleton t.val)) ∧
    (∀ z : Γ(Y K,W.val), t.val*z ∈ Ideal.span (Set.singleton s.val) →
      z ∈ Ideal.span (Set.singleton s.val)) := by
  subst W
  have hT : t.val = r.tτ.val := ht.trans r.tau_eq.symm
  have hS : r.tg.val = s.val := hs
  rw [hT,←hS]
  exact ⟨r.pair,r.g_regular,r.tau_regular⟩

theorem original_Coble_DVR_GammaA_reciprocal_ordered_native_pair_exact
    (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A)
    (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q) :
    I K A = Ideal.span (insert Q.t.val (Set.singleton P.s.val)) ∧
    (∀ z : Γ(Y K,(U K A).val), P.s.val*z ∈ Ideal.span (Set.singleton Q.t.val) →
      z ∈ Ideal.span (Set.singleton Q.t.val)) ∧
    (∀ z : Γ(Y K,(U K A).val), Q.t.val*z ∈ Ideal.span (Set.singleton P.s.val) →
      z ∈ Ideal.span (Set.singleton P.s.val)) := by
  obtain ⟨r,hr,hG⟩ := originalCobleDVRActualGammaA_reciprocal_pair_source K A
  exact actual_reciprocal_pair_from_same_values K r (U K A) hr Q.t P.s Q.ht
    (hG.trans P.hs.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
