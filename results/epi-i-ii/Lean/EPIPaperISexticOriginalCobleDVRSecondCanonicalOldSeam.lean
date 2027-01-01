import EPIPaperISexticOriginalCobleDVRSecondGlobalOriginalOldClosure

/-! Once the canonical schematic old closure is identified over the
original old fibre, its inverse section has the original Γ as its
scheme-theoretic seam with the one global W. This does not assume
that the union exhausts the central fibre. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev o := originalCobleDVRSecondOldClosureToOriginal K v
private abbrev x := originalCobleDVRSecondOldClosureToCentral K v
private abbrev p := originalCobleDVRSecondCentralToOld K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev q := originalCobleDVRSecondGlobalWToGamma K v
private abbrev a := originalCobleActualStrictTransformInclusion K

variable [IsIso (o K v)]

abbrev originalCobleDVRSecondCanonicalOldSection :
    OriginalCobleGluedOldArm K ⟶ OriginalCobleDVRSecondCentralFibre K v :=
  inv (o K v) ≫ x K v

theorem originalCobleDVRSecondCanonicalOldSection_over_old :
    originalCobleDVRSecondCanonicalOldSection K v ≫ p K v = 𝟙 _ :=
  (Category.assoc _ _ _).trans (IsIso.inv_hom_id (o K v))

theorem originalCobleDVRSecondCanonicalOldSection_isClosedImmersion :
    IsClosedImmersion (originalCobleDVRSecondCanonicalOldSection K v) := by
  let _ : IsClosedImmersion (x K v) := originalCobleDVRSecondOldClosureToCentral_isClosedImmersion K v
  change IsClosedImmersion (inv (o K v) ≫ x K v)
  infer_instance

private theorem seam_comm :
    (a K ≫ originalCobleDVRSecondCanonicalOldSection K v) ≫ p K v = (𝟙 _) ≫ a K :=
  (Category.assoc _ _ _).trans
    ((congrArg (fun f : OriginalCobleGluedOldArm K ⟶ OriginalCobleGluedOldArm K => a K ≫ f)
      (originalCobleDVRSecondCanonicalOldSection_over_old K v)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))

abbrev originalCobleDVRSecondCanonicalOldSeamToW :
    OriginalCobleActualStrictTransform K ⟶ OriginalCobleDVRSecondGlobalExceptionalOverGamma K v :=
  (originalCobleDVRSecondGlobalWToCentral_over_Gamma_cartesian K v).lift
    (a K ≫ originalCobleDVRSecondCanonicalOldSection K v) (𝟙 _) (seam_comm K v)

theorem originalCobleDVRSecondCanonicalOldSeam_over_originalGamma :
    originalCobleDVRSecondCanonicalOldSeamToW K v ≫ q K v = 𝟙 _ :=
  (originalCobleDVRSecondGlobalWToCentral_over_Gamma_cartesian K v).lift_snd _ _ _

theorem originalCobleDVRSecondCanonicalOldSeam_cartesian :
    IsPullback (a K) (originalCobleDVRSecondCanonicalOldSeamToW K v)
      (originalCobleDVRSecondCanonicalOldSection K v) (w K v) := by
  let s := originalCobleDVRSecondCanonicalOldSection K v
  let b := originalCobleDVRSecondCanonicalOldSeamToW K v
  let H := originalCobleDVRSecondGlobalWToCentral_over_Gamma_cartesian K v
  have hS : s ≫ p K v = 𝟙 _ := originalCobleDVRSecondCanonicalOldSection_over_old K v
  have hG : b ≫ q K v = 𝟙 _ := originalCobleDVRSecondCanonicalOldSeam_over_originalGamma K v
  have hOuter : IsPullback (a K) (b ≫ q K v) (s ≫ p K v) (a K) :=
    (congrArg₂ (fun f g => IsPullback (a K) f g (a K)) hG hS).mpr IsPullback.of_id_snd
  exact IsPullback.of_bot hOuter (H.lift_fst _ _ _).symm H

end EPIPaperISexticProj.E0AlgebraicSpecialization
