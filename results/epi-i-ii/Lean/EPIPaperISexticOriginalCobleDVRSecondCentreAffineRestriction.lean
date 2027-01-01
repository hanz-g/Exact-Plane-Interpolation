import EPIPaperISexticOriginalCobleDVRSecondOriginalAffineReesTransition
import EPIPaperISexticOriginalCobleDVRSecondCenterAffineChart

/-! The native ring restriction between any two actual first affines
induces the canonical restriction of the original centre quotient.
Its spectrum triangle is over the actual original Γ. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev A (U : (Y K v).affineOpens) := Γ(Y K v,U.val)
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev j := originalCobleDVRSecondCenterAffineChart K v
private abbrev i := originalCobleDVRSecondCenterInclusion K v

def originalCobleDVRSecondCentreAffineRestriction
    {U V : (Y K v).affineOpens} (h : V≤U) : D K v U →+* D K v V :=
  let f := (originalCobleDVRSecondAffineRestriction K v h).hom
  Ideal.Quotient.lift (I K v U) ((Ideal.Quotient.mk (I K v V)).comp f)
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr
      ((congrArg (fun J : Ideal (A K v V) => f a∈J)
        (originalCobleDVRSecondCentre_restriction_eq K v h)).mp (Ideal.mem_map_of_mem f ha)))

theorem originalCobleDVRSecondCentreAffineRestriction_on_coeff
    {U V : (Y K v).affineOpens} (h : V≤U) (a : A K v U) :
    originalCobleDVRSecondCentreAffineRestriction K v h (Ideal.Quotient.mk (I K v U) a) =
      Ideal.Quotient.mk (I K v V) ((originalCobleDVRSecondAffineRestriction K v h) a) := rfl

theorem originalCobleDVRSecondCentreAffineRestriction_over_Gamma
    {U V : (Y K v).affineOpens} (h : V≤U) :
    Spec.map (CommRingCat.ofHom (originalCobleDVRSecondCentreAffineRestriction K v h)) ≫
      j K v U = j K v V := by
  let f := originalCobleDVRSecondAffineRestriction K v h
  let κ := CommRingCat.ofHom (originalCobleDVRSecondCentreAffineRestriction K v h)
  let q₀ := CommRingCat.ofHom (Ideal.Quotient.mk (I K v U))
  let q₁ := CommRingCat.ofHom (Ideal.Quotient.mk (I K v V))
  let _ : IsClosedImmersion (i K v) := originalCobleDVRSecondCenter_isClosedImmersion K v
  have hc : q₀ ≫ κ = f ≫ q₁ := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (originalCobleDVRSecondCentreAffineRestriction_on_coeff K v h)
  have hSpec : Spec.map κ ≫ Spec.map q₀ = Spec.map q₁ ≫ Spec.map f :=
    (Spec.map_comp q₀ κ).symm.trans ((congrArg Spec.map hc).trans (Spec.map_comp f q₁))
  have hU : Spec.map f ≫ U.property.fromSpec = V.property.fromSpec :=
    U.property.map_fromSpec V.property (homOfLE h).op
  apply (cancel_mono (i K v)).mp
  calc
    _ = Spec.map κ ≫ (j K v U ≫ i K v) := Category.assoc _ _ _
    _ = Spec.map κ ≫ Spec.map q₀ ≫ U.property.fromSpec :=
      congrArg (fun w => Spec.map κ ≫ w) (originalCobleDVRSecondCenterAffineChart_over_first K v U)
    _ = (Spec.map κ ≫ Spec.map q₀) ≫ U.property.fromSpec := (Category.assoc _ _ _).symm
    _ = (Spec.map q₁ ≫ Spec.map f) ≫ U.property.fromSpec := congrArg (fun w => w ≫ U.property.fromSpec) hSpec
    _ = Spec.map q₁ ≫ V.property.fromSpec := (Category.assoc _ _ _).trans
      (congrArg (fun w => Spec.map q₁ ≫ w) hU)
    _ = _ := (originalCobleDVRSecondCenterAffineChart_over_first K v V).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
