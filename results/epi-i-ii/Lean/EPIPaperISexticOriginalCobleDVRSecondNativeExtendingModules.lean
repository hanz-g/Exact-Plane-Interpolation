import EPIPaperISexticOriginalCobleDVRFirstExceptionalIdealSpecialization
import EPIPaperISexticOriginalCobleDVRSecondOriginalGlobalReesGlue
import EPISchemeActualIdealTimesModule

/-! The exact native A/B model for the original single -qW twist.
All objects are built from the original first/second Rees and their
actual ideal inclusions. No asserted old restriction or generic-rank
identification is built into these definitions. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev Iw := (originalCobleDVRSecondGlobalExceptionalInclusion K v).ker
private abbrev p := originalCobleDVRFirstProjection K v
private abbrev π := originalCobleDVRSecondGlobalProjection K v

abbrev originalCobleDVRFirstPulledPlaneTwist (d : ℕ) : (F K v).Modules :=
  (pullback (p K v)).obj (Proj.twistingSheaf (originalCobleDVRPlaneGrading K) (d : ℤ))

/-- (J_{mathrm{first}}^m mathcal{O}(d)) in its native ambient
plane-twist module, for an arbitrary natural m. -/
abbrev originalCobleDVRFirstMarkedPlaneTwist (d m : ℕ) : (F K v).Modules :=
  (idealTimesModule ((J K v)^m) (originalCobleDVRFirstPulledPlaneTwist K v d)).toSheafOfModules

/-- Source of the actual native description, (pi^*J_{mathrm{first}}^t). -/
abbrev originalCobleDVRSecondExtendingSource (t : ℕ) : (X K v).Modules :=
  (pullback (π K v)).obj ((J K v)^t).sheaf

/-- Target before the last W twist, (pi^*(J_{mathrm{first}}^{2q}mathcal O(d))). -/
abbrev originalCobleDVRSecondExtendingAmbient (d q : ℕ) : (X K v).Modules :=
  (pullback (π K v)).obj (originalCobleDVRFirstMarkedPlaneTwist K v d (2*q))

/-- The actual (I_W^q)-multiple of the same native target on the
original whole second Rees. -/
abbrev originalCobleDVRSecondExtendingTarget (d q : ℕ) : (X K v).Modules :=
  (idealTimesModule ((Iw K v)^q) (originalCobleDVRSecondExtendingAmbient K v d q)).toSheafOfModules

abbrev originalCobleDVRSecondExtendingTargetInclusion (d q : ℕ) :
    originalCobleDVRSecondExtendingTarget K v d q ⟶
      originalCobleDVRSecondExtendingAmbient K v d q :=
  inclusion ((Iw K v)^q) (originalCobleDVRSecondExtendingAmbient K v d q)

end EPIPaperISexticProj.E0AlgebraicSpecialization
