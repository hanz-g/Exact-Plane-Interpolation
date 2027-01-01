import EPIPaperISexticOriginalCobleDVRSecondOriginalGlobalCentralFibre

/-! Read the ideal of the genuine whole original second coefficient
fibre on every actual affine open. No old/W union assertion or
regularity of the parameter is needed for this principal equation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private theorem map_native_span_singleton {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (a : A) :
    Ideal.map f (Ideal.span (Set.singleton a)) = Ideal.span (Set.singleton (f a)) :=
  (Ideal.map_span f _).trans
    (congrArg (fun s : Set B => Ideal.span s) (show (f : A → B) '' Set.singleton a = Set.singleton (f a) from Set.image_singleton))

/-- The actual coefficient projection on the same global second Rees. -/
abbrev originalCobleDVRSecondCoefficientProjection :
    OriginalCobleDVRSecondGlobalRees K v ⟶ Spec (CommRingCat.of (PowerSeries K)) :=
  originalCobleDVRSecondGlobalProjection K v ≫ originalCobleDVRFirstCoefficientProjection K v

/-- The parameter of the manuscript, read as a genuine global function
of the original whole second Rees. -/
abbrev originalCobleDVRSecondGlobalParameter : Γ(OriginalCobleDVRSecondGlobalRees K v,⊤) :=
  (originalCobleDVRSecondCoefficientProjection K v).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (PowerSeries K))).inv PowerSeries.X)

theorem originalCobleDVRSecondCentralToGlobal_isClosedImmersion :
    IsClosedImmersion (originalCobleDVRSecondCentralToGlobal K v) := by
  let _ : IsClosedImmersion (originalCobleDVROldToFirst K v) :=
    originalCobleDVROldToFirst_isClosedImmersion K v
  change IsClosedImmersion (CategoryTheory.Limits.pullback.fst (originalCobleDVRSecondGlobalProjection K v)
    (originalCobleDVROldToFirst K v))
  infer_instance

theorem originalCobleDVRSecondCentral_affine_kernel_eq_span_parameter
    (U : (OriginalCobleDVRSecondGlobalRees K v).affineOpens) :
    (originalCobleDVRSecondCentralToGlobal K v).ker.ideal U =
      Ideal.span (Set.singleton
        (((OriginalCobleDVRSecondGlobalRees K v).presheaf.map U.val.leTop.op)
          (originalCobleDVRSecondGlobalParameter K v))) := by
  simp only [originalCobleDVRSecondCentral_kernel_is_tau, Scheme.IdealSheafData.comap_ofIdealTop,
    Scheme.IdealSheafData.ofIdealTop_ideal, map_native_span_singleton]
  rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
