import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteNormalizedNativeRows
import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalNormalizedNativeRows
import EPIPaperISexticOriginalCobleDVRSecondWOffANormalizedNativeRows
import EPIPaperISexticOriginalCobleWChosenNativeRowFrameCover

/-! Exact original Euler row ancestry for the physical frame cover:
on Γ_A retain the actual chosen A,Q,P, using finite native row on horizontal Z (1) and reciprocal native row on horizontal X (0);
off A retain the actual chosen physical T and its normalized row.
The row type includes the literal actual coordinate lifts and range. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev T (b : Bool) := OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b
private abbrev δA (A : D K) := originalCobleDVRActualGammaAFiniteEulerDelta K A
private abbrev PA (A : D K) (r : Q K A) :=
  originalCobleDVRSecondW_axisEulerProjection K (v K) (U K A) r.t r.s r.R 1 0 (δA K A) false
private abbrev B (b : Bool) (S : T K b) := OriginalCobleDVRSecondCentreAffineRing K (v K) S.r.U
private abbrev c (b : Bool) (S : T K b) := (originalCobleDVRSecondPhysicalAxisChosenRead K (v K) b S)
    (originalCobleDVRSecondAxisEulerNumerator K b) * (↑(S.d⁻¹) : B K b S)
private abbrev δ (b : Bool) (S : T K b) :=
  ((originalCobleDVRSecondPhysicalAxisChosenRead K (v K) b S) Polynomial.X)^2

abbrev OriginalCobleWActualGammaARow (A : D K) (r : Q K A) (i : Fin 2) :=
  OriginalCobleWLocalNativeEulerRow K (v K) (U K A) r.t r.s (PA K A r) i
    (if i=0 then 1 else δA K A) (if i=0 then 0 else 1)

abbrev OriginalCobleWActualGammaAReciprocalRow (A : D K) (r : Q K A)
    (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r) (i : Fin 2) :=
  OriginalCobleWLocalNativeEulerRow K (v K) (U K A) r.t P.s
    (originalCobleDVRSecondW_axisEulerProjection K (v K) (U K A) r.t P.s P.R 1 0
      (originalCobleDVRActualGammaAReciprocalEulerDelta K A) true) i
    (if i=0 then originalCobleDVRActualGammaAReciprocalEulerDelta K A else 1)
    (if i=0 then -1 else 0)

abbrev OriginalCobleWActualOffARow (b : Bool) (S : T K b) (i : Fin 2) :=
  OriginalCobleWLocalNativeEulerRow K (v K) S.r.U S.r.tτ S.r.tg
    (originalCobleDVRSecondPhysicalAxisChosenProjection K (v K) b S) i
    (if b then if i=0 then δ K b S*(S.a : B K b S) else (S.a : B K b S)
     else if i=0 then (S.a : B K b S) else δ K b S*(S.a : B K b S))
    (if b then if i=0 then -1-δ K b S*c K b S else -c K b S
     else if i=0 then -c K b S else 1-δ K b S*c K b S)

inductive OriginalCobleWActualEulerNativeRowChoice (A : D K) (r : Q K A)
    (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r) (a i : Fin 2)
  | gammaA (ha : a=1) (s : OriginalCobleWActualGammaARow K A r i)
  | gammaAReciprocal (ha : a=0) (s : OriginalCobleWActualGammaAReciprocalRow K A r P i)
  | offA (b : Bool) (ha : a=(if b then 0 else 1)) (S : T K b) (s : OriginalCobleWActualOffARow K b S i)

def originalCobleWActualEulerNativeChosenRow {A : D K} {r : Q K A}
    {P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r} {a i : Fin 2} :
    OriginalCobleWActualEulerNativeRowChoice K A r P a i → OriginalCobleWNativeChosenRow K (v K)
  | .gammaA _ s => ⟨U K A,s.index⟩
  | .gammaAReciprocal _ s => ⟨U K A,s.index⟩
  | .offA _ _ S s => ⟨S.r.U,s.index⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
