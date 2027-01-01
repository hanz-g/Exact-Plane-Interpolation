import EPIPaperISexticOriginalCobleDVRSecondOriginalGlobalCentralFibre

/-! The candidate old component is the schematic closure of the
actual complement of W in the actual coefficient central fibre.
Its ambient kernel is also the composite-puncture kernel. No chart
comparison or global isomorphism back to the original old fibre is
asserted in this definition. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

abbrev originalCobleDVRSecondAmbientWithoutW :
    (OriginalCobleDVRSecondGlobalRees K v).Opens :=
  (originalCobleDVRSecondGlobalWToSecond K v).ker.support.compl

abbrev originalCobleDVRSecondCentralWithoutW :
    (OriginalCobleDVRSecondCentralFibre K v).Opens :=
  (originalCobleDVRSecondCentralToGlobal K v) ⁻¹ᵁ (originalCobleDVRSecondAmbientWithoutW K v)

abbrev originalCobleDVRSecondCentralPunctureToGlobal :
    (originalCobleDVRSecondCentralWithoutW K v).toScheme ⟶ OriginalCobleDVRSecondGlobalRees K v :=
  (originalCobleDVRSecondCentralWithoutW K v).ι ≫ originalCobleDVRSecondCentralToGlobal K v

abbrev originalCobleDVRSecondOldClosureIdeal :
    (OriginalCobleDVRSecondCentralFibre K v).IdealSheafData :=
  ((originalCobleDVRSecondCentralWithoutW K v).ι).ker

abbrev OriginalCobleDVRSecondOldClosure := (originalCobleDVRSecondOldClosureIdeal K v).subscheme

abbrev originalCobleDVRSecondOldClosureToCentral :
    OriginalCobleDVRSecondOldClosure K v ⟶ OriginalCobleDVRSecondCentralFibre K v :=
  (originalCobleDVRSecondOldClosureIdeal K v).subschemeι

abbrev originalCobleDVRSecondOldClosureToOriginal :
    OriginalCobleDVRSecondOldClosure K v ⟶ OriginalCobleGluedOldArm K :=
  originalCobleDVRSecondOldClosureToCentral K v ≫ originalCobleDVRSecondCentralToOld K v

theorem originalCobleDVRSecondOldClosure_ambient_kernel :
    (originalCobleDVRSecondOldClosureToCentral K v ≫ originalCobleDVRSecondCentralToGlobal K v).ker =
      (originalCobleDVRSecondCentralPunctureToGlobal K v).ker := by
  let p := (originalCobleDVRSecondCentralWithoutW K v).ι
  let c := originalCobleDVRSecondCentralToGlobal K v
  let X := OriginalCobleDVRSecondCentralFibre K v
  exact (Scheme.Hom.ker_comp p.ker.subschemeι c).trans
    ((congrArg (fun L : X.IdealSheafData => L.map c)
      (Scheme.IdealSheafData.ker_subschemeι p.ker)).trans (Scheme.Hom.ker_comp p c).symm)

theorem originalCobleDVRSecondOldClosureToCentral_isClosedImmersion :
    IsClosedImmersion (originalCobleDVRSecondOldClosureToCentral K v) :=
  inferInstance

end EPIPaperISexticProj.E0AlgebraicSpecialization
