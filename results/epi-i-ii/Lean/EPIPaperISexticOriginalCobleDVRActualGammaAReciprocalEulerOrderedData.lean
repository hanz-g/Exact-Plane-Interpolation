import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalRawOrdered
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerOrderedData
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

structure OriginalCobleDVRActualGammaAReciprocalEulerOrderedData
    (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A) where
  s : actualReesIndex (I K A)
  hs : s.val=S K A (gInf K A)
  R : OriginalCobleDVRSecondWOrderedBinaryReadback K (v K) (U K A) Q.t s


theorem originalCobleDVRActualGammaAReciprocalEulerOrderedData_nonempty
    (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A) :
    Nonempty (OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q) := by
  obtain ⟨t,s,ht,hs,⟨R⟩⟩ := originalCobleDVRActualGammaA_reciprocal_raw_ordered K A
  have ht' : t=Q.t := Subtype.ext (ht.trans Q.ht.symm)
  exact ⟨⟨s,hs,ht' ▸ R⟩⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
