import EPIPaperISexticOriginalCobleDVRSecondActualPrincipalFibre

/-! The global W ideal cuts out the original Γ on the genuine old
section. This is a schematic pullback identity, not a claim about
pullback of its ideal module or construction of the old section. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

theorem ker_cartesian_closed {P X Y Z : Scheme.{u}}
    {i' : P ⟶ X} {g : P ⟶ Z} {f : X ⟶ Y}
    (i : Z ⟶ Y) [IsClosedImmersion i] (h : IsPullback i' g f i) :
    i'.ker = i.ker.comap f := by
  rw [← h.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    ker_fst_of_isClosedImmersion]

/-- The two actual closed W arrows give the same pulled ideal
on the actual central coefficient fibre. -/
theorem originalCobleDVRSecondGlobalW_ambient_ideal_cuts_to_central_W :
    ((originalCobleDVRSecondGlobalExceptionalInclusion K v).ker).comap
        (originalCobleDVRSecondCentralToGlobal K v) =
      (originalCobleDVRSecondGlobalWToCentral K v).ker := by
  let W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
  let w := originalCobleDVRSecondGlobalWToSecond K v
  let z := originalCobleDVRSecondCentralToGlobal K v
  let a := originalCobleDVRSecondGlobalWToCentral K v
  let _ : IsClosedImmersion z := originalCobleDVRSecondCentralToGlobal_isClosedImmersion K v
  let _ : IsClosedImmersion (originalCobleDVRSecondCenterInclusion K v) :=
    originalCobleDVRSecondCenter_isClosedImmersion K v
  let _ : IsClosedImmersion w :=
    (inferInstance : IsClosedImmersion (pullback.fst (originalCobleDVRSecondGlobalProjection K v)
      (originalCobleDVRSecondCenterInclusion K v)))
  have h : IsPullback a (𝟙 W) z w :=
    IsPullback.of_vert_isIso_mono
      ⟨(originalCobleDVRSecondGlobalWToCentral_over_ambient K v).trans (Category.id_comp w).symm⟩
  exact (congrArg (fun I => I.comap z)
    (originalCobleDVRSecondGlobalW_same_kernel K v).symm).trans (ker_cartesian_closed w h).symm

/-- On the same old scheme over the identity, the actual W ideal pulls
back to the actual strict-transform ideal. The old section is the sole
input; no schematic union or local freeness is assumed. -/
theorem originalCobleDVRSecondGlobalW_ambient_ideal_cuts_to_old_Gamma
    (x : OriginalCobleGluedOldArm K ⟶ OriginalCobleDVRSecondCentralFibre K v)
    (hx : x ≫ originalCobleDVRSecondCentralToOld K v = 𝟙 (OriginalCobleGluedOldArm K)) :
    ((originalCobleDVRSecondGlobalExceptionalInclusion K v).ker).comap
        (x ≫ originalCobleDVRSecondCentralToGlobal K v) =
      originalCobleStrictTransformIdeal K := by
  let I := (originalCobleDVRSecondGlobalExceptionalInclusion K v).ker
  let z := originalCobleDVRSecondCentralToGlobal K v
  let r := originalCobleDVRSecondCentralToOld K v
  let H := originalCobleStrictTransformIdeal K
  let a := originalCobleDVRSecondGlobalWToCentral K v
  have h : a.ker = H.comap r := by
    have ha := ker_cartesian_closed H.subschemeι
      (originalCobleDVRSecondGlobalWToCentral_over_Gamma_cartesian K v)
    exact ha.trans (congrArg (fun J => J.comap r) (ker_subschemeι H))
  calc
    I.comap (x ≫ z) = (I.comap z).comap x := comap_comp I x z
    _ = a.ker.comap x := congrArg (fun D => D.comap x)
      (originalCobleDVRSecondGlobalW_ambient_ideal_cuts_to_central_W K v)
    _ = (H.comap r).comap x := congrArg (fun D => D.comap x) h
    _ = H.comap (x ≫ r) := (comap_comp H x r).symm
    _ = H := (congrArg (fun g => H.comap g) hx).trans (comap_id H)

end EPIPaperISexticProj.E0AlgebraicSpecialization
