import EPIPaperISexticOriginalCobleDVRSecondOriginalGlobalCentralFibre
import EPIPaperISexticOriginalCobleOldSeamFunctorTransfer
import EPIActualClosedUnionNativeDetection

/-! The exact §13.3 W-detection consumer, for the *actual original*
second central fibre and its *actual* exceptional component. The true
old closed component, schematic seam and scheme-theoretic union are
explicit geometry inputs, not premises named after the conclusion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualClosedBoundary EPI.ActualOpenDualFrame
open EPIPaperISexticProj
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev Z := OriginalCobleDVRSecondCentralFibre K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev iW := originalCobleDVRSecondGlobalWToCentral K v
private abbrev Old := OriginalCobleGluedOldArm K
private abbrev I := originalCobleStrictTransformIdeal K

/-- The original old component, the schematic old–W seam, and the
schematic union on the actual coefficient fibre. The old arrow must
lie over the identity of this same original marked old blowup. -/
structure OriginalCobleDVRSecondClosedUnionData where
  iX : Old K ⟶ Z K v
  oldOver : iX ≫ originalCobleDVRSecondCentralToOld K v = 𝟙 (Old K)
  oldClosed : IsClosedImmersion iX
  sW : (I K).subscheme ⟶ W K v
  seam : IsPullback (I K).subschemeι sW iX (iW K v)
  unionIdeals : iX.ker ⊓ (iW K v).ker = ⊥

/-- Only W is needed to detect the actual central native morphism once
the original schematic union and actual old-line identifications exist.
There is no requirement that either component restriction be nonzero. -/
theorem originalCobleDVRSecond_restrict_native_Hom_to_W_injective
    (D : OriginalCobleDVRSecondClosedUnionData K v)
    (d : ℕ) (hd : d < 6) (t : ℕ) {A B : (Z K v).Modules}
    (hB : HasNativeCofinalFrames B)
    (eA : (pullback D.iX).obj A ≅ ((originalCobleOldExceptionalIdeal K)^t).sheaf)
    (eB : (pullback D.iX).obj B ≅
      (pullback (originalCobleGluedOldProjection K)).obj
        (Proj.twistingSheaf (planeGrade K) (d : ℤ))) :
    Function.Injective (fun a : A ⟶ B => (pullback (iW K v)).map a) := by
  let _ : IsClosedImmersion D.iX := D.oldClosed
  let _ : IsClosedImmersion (iW K v) := originalCobleDVRSecondGlobalWToCentral_isClosedImmersion K v
  intro a b hab
  have hW : (pullback (iW K v)).map a = (pullback (iW K v)).map b := hab
  have hzeroW : (pullback (iW K v)).map (a - b) = 0 := by
    rw [Functor.map_sub, hW, sub_self]
  have hzeroOld := originalCobleOld_pullback_eq_zero_from_other_arm K D.iX (iW K v)
    D.sW D.seam.w d hd t eA eB (a - b) hzeroW
  exact sub_eq_zero.mp
    (native_hom_eq_zero_of_pullbacks_on_closed_union D.iX (iW K v)
      D.unionIdeals hB (a - b) hzeroOld hzeroW)

end EPIPaperISexticProj.E0AlgebraicSpecialization
