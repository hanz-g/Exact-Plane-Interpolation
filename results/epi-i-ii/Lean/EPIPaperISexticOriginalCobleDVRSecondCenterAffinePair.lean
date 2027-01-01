import EPIPaperISexticOriginalCobleDVRSecondCenter
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! The actual parameter on the affine chart of the first glued Coble
family. Its zero ideal is the kernel of the actual old-fibre section
map. The second center is still the old strict Γ, not a replacement. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
local notation "R" => PowerSeries K
local notation "Y" => originalCobleDVRFirstGlued K v
local notation "Old" => OriginalCobleGluedOldArm K
local notation "p" => originalCobleDVRFirstCoefficientProjection K v
local notation "j" => originalCobleDVROldToFirst K v

def originalCobleDVRSecondAffineCoeff (U : (Y).affineOpens) : R →+* Γ(Y,U.val) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (p).appLE ⊤ U.val le_top).hom

def originalCobleDVRSecondAffineTau (U : (Y).affineOpens) : Γ(Y,U.val) :=
  originalCobleDVRSecondAffineCoeff K v U (PowerSeries.X : R)

def originalCobleDVRSecondAffineOldOpen (U : (Y).affineOpens) : (Old).affineOpens := by
  let _ : IsClosedImmersion j := originalCobleDVROldToFirst_isClosedImmersion K v
  exact ⟨(j) ⁻¹ᵁ U.val, U.property.preimage j⟩

def originalCobleDVRSecondAffineReduction (U : (Y).affineOpens) :
    Γ(Y,U.val) →+* Γ(Old,(originalCobleDVRSecondAffineOldOpen K v U).val) :=
  ((j).app U.val).hom

theorem originalCobleDVRSecondAffineReduction_surjective (U : (Y).affineOpens) :
    Function.Surjective (originalCobleDVRSecondAffineReduction K v U) := by
  let _ : IsClosedImmersion j := originalCobleDVROldToFirst_isClosedImmersion K v
  exact (j).app_surjective U.val U.property

theorem originalCobleDVRSecondAffineReduction_kernel (U : (Y).affineOpens) :
    RingHom.ker (originalCobleDVRSecondAffineReduction K v U) =
      Ideal.span ({originalCobleDVRSecondAffineTau K v U} : Set Γ(Y,U.val)) := by
  let _ : IsClosedImmersion j := originalCobleDVROldToFirst_isClosedImmersion K v
  let J : Ideal R := Ideal.span ({(PowerSeries.X : R)} : Set R)
  let α := originalCobleDVRSecondAffineCoeff K v U
  have h₁ : RingHom.ker (originalCobleDVRSecondAffineReduction K v U) = (j).ker.ideal U :=
    (Scheme.Hom.ker_apply j U).symm
  have h₂ : (j).ker.ideal U =
      ((Scheme.IdealSheafData.ofIdealTop
        (J.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).comap p).ideal U :=
    congrArg (fun I : (Y).IdealSheafData => I.ideal U)
      (originalCobleDVROldFibre_ker_is_tau_pullback K v)
  have h₃ :
      ((Scheme.IdealSheafData.ofIdealTop
        (J.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).comap p).ideal U = J.map α :=
  by
    simp only [Scheme.IdealSheafData.comap_ofIdealTop, Scheme.IdealSheafData.ofIdealTop_ideal,
      Ideal.map_map, α, originalCobleDVRSecondAffineCoeff, Scheme.Hom.appLE]
    rfl
  have h₄ : J.map α = Ideal.span ({originalCobleDVRSecondAffineTau K v U} : Set Γ(Y,U.val)) := by
    change (Ideal.span (Set.singleton (PowerSeries.X : R))).map α =
      Ideal.span (Set.singleton (α PowerSeries.X))
    rw [Ideal.map_span]
    exact congrArg (fun T : Set Γ(Y,U.val) => Ideal.span T)
      (Set.image_singleton (f := ⇑α) (a := (PowerSeries.X : R)))
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- On U the actual second-center ideal is the inverse image along the
actual old-fibre section map of the original strict-transform ideal. -/
theorem originalCobleDVRSecondAffineCenter_comap (U : (Y).affineOpens) :
    (originalCobleDVRSecondCenter K v).ideal U =
      ((originalCobleStrictTransformIdeal K).ideal (originalCobleDVRSecondAffineOldOpen K v U)).comap
        (originalCobleDVRSecondAffineReduction K v U) := by
  let V := originalCobleDVRSecondAffineOldOpen K v U
  let i := originalCobleActualStrictTransformInclusion K
  let _ : IsClosedImmersion i := by
    change IsClosedImmersion (originalCobleStrictTransformIdeal K).subschemeι
    infer_instance
  let _ : IsClosedImmersion j := originalCobleDVROldToFirst_isClosedImmersion K v
  let _ : IsClosedImmersion (i ≫ j) := IsClosedImmersion.comp _ _
  have hi : (originalCobleStrictTransformIdeal K).ideal V = RingHom.ker (i.app V.val).hom := by
    have he : i.ker = originalCobleStrictTransformIdeal K := by
      change (originalCobleStrictTransformIdeal K).subschemeι.ker = _
      exact Scheme.IdealSheafData.ker_subschemeι _
    exact (congrArg (fun I : (Old).IdealSheafData => I.ideal V) he).symm.trans
      (Scheme.Hom.ker_apply i V)
  let h := ((j).app U.val).hom
  let g := (i.app ((j) ⁻¹ᵁ U.val)).hom
  have hcomp : RingHom.ker ((i ≫ j).app U.val).hom = RingHom.ker (g.comp h) := rfl
  have hi' : (originalCobleStrictTransformIdeal K).ideal V = RingHom.ker g := hi
  have hmap : ((originalCobleStrictTransformIdeal K).ideal V).comap h =
      (RingHom.ker g).comap h :=
    congrArg (fun P : Ideal Γ(Old, (j) ⁻¹ᵁ U.val) => P.comap h) hi'
  change (i ≫ j).ker.ideal U = ((originalCobleStrictTransformIdeal K).ideal V).comap h
  exact (Scheme.Hom.ker_apply (i ≫ j) U).trans
    (hcomp.trans ((RingHom.comap_ker g h).symm.trans hmap.symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
