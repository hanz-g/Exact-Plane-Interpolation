import EPIPaperISexticOriginalCobleDVRActualGammaAFrameUnitSections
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


theorem originalCobleDVRActualGammaA_reciprocal_pair_source
    (A : D K) :
    ∃ r : OriginalCobleDVRSecondCentralPairIndex K (v K),
      ∃ h : r.U=U K A,
        cast (congrArg (fun W : (Y K).affineOpens => (Γ(Y K,W.val) : Type u)) h) r.tg.val =
          S K A (gInf K A) := by
  obtain ⟨_,r,_,hr,_,hG,_,_⟩ := originalCobleDVRActualGammaA_Euler_second_pairs_for_frame K A
  have hL : l K A (gInf K A)=(l K A A.y)^4*l K A (g K A)+(l K A A.y)^2*l K A (τ K) :=
    (map_add (l K A) _ _).trans (congrArg₂ (· + ·)
      ((map_mul (l K A) _ _).trans (congrArg (fun z => z*l K A (g K A)) (map_pow (l K A) A.y 4)))
      ((map_mul (l K A) _ _).trans (congrArg (fun z => z*l K A (τ K)) (map_pow (l K A) A.y 2))))
  exact ⟨r,hr,hG.trans (congrArg (E K A) hL.symm)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
