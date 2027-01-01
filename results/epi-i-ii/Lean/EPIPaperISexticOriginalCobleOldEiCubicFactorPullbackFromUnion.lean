import EPIPaperISexticOriginalCobleOldGammaExceptionalSchematicUnion
import EPIPaperISexticOriginalCobleOldGammaTwiceExceptionalCutIdeal
import EPIActualPullbackOpenFrame

/-! The chosen common F/C² trivialization on the literal original
Γ∪E_i restricts to the same actual individual exceptional fibre
through its actual inclusion into that union. This is a pullback of
a native module, never the image ideal in O_{E_i}. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev j (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev b (i : Fin 10) := originalCobleOldExceptionalToGammaUnion K i
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def originalCobleOldEiCubicFactorPullbackFrame
    (i : Fin 10) (eZ : O (Z K i) ≅ (Scheme.Modules.pullback (j K i)).obj ((D K i).sheaf)) :
    O (E K i) ≅ (Scheme.Modules.pullback (p K i)).obj ((D K i).sheaf) :=
  let Q := (D K i).sheaf
  (EPI.ActualPullbackOpenFrame.pullbackUnitIso (b K i)).symm ≪≫
    (Scheme.Modules.pullback (b K i)).mapIso eZ ≪≫
    (pullbackComp (b K i) (j K i)).app Q ≪≫
    (pullbackCongr (original_coble_old_Gamma_and_labelled_Ei_inclusions_over_Y K i).2).app Q

end EPIPaperISexticProj.E0AlgebraicSpecialization
