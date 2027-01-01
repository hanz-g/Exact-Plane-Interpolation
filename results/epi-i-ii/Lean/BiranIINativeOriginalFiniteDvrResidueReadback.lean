import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Original Prop2.1 finite trait extension: for the actual selected
maximal Q of the finite integral closure, the localization D=C_Q
is not asserted finite over R. Rather, its actual closed residue
field is finite over the original residue field and hence is exactly
the original algebraically closed field via the canonical map. This
preserves the original closed marking under the specified local b. -/
namespace BiranII.NativeOriginalFiniteDvrResidueReadback
open IsLocalRing
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_finite_dvr_residue_readback
    (R C : Type u) [CommRing R] [IsLocalRing R] [IsAlgClosed (ResidueField R)]
    [CommRing C] [Algebra R C] [Module.Finite R C]
    (Q : Ideal C) [Q.IsMaximal]
    (hb : IsLocalHom ((algebraMap C (Localization.AtPrime Q)).comp (algebraMap R C))) :
    let D := Localization.AtPrime Q
    let b := (algebraMap C D).comp (algebraMap R C)
    ∃ e : ResidueField R ≃+* ResidueField D,
      e.toRingHom.comp (residue R) = (residue D).comp b := by
  intro D b
  let _ : Algebra R D := inferInstanceAs (Algebra R (Localization.AtPrime Q))
  let _ : IsScalarTower R C D :=
    inferInstanceAs (IsScalarTower R C (Localization.AtPrime Q))
  have hB : algebraMap R D = b := IsScalarTower.algebraMap_eq R C D
  let _ : IsLocalHom (algebraMap R D) := hB.symm ▸ hb
  let _ : Module.Finite C (ResidueField D) :=
    inferInstanceAs (Module.Finite C Q.ResidueField)
  let _ : Module.Finite R (ResidueField D) := Module.Finite.trans C _
  let _ : Module.Finite (ResidueField R) (ResidueField D) :=
    Module.Finite.of_restrictScalars_finite R _ _
  let _ : Algebra.IsIntegral (ResidueField R) (ResidueField D) := inferInstance
  let e := RingEquiv.ofBijective (algebraMap (ResidueField R) (ResidueField D))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := ResidueField R) (K := ResidueField D))
  refine ⟨e,?_⟩
  ext x
  change algebraMap (ResidueField R) (ResidueField D) (residue R x) = residue D (b x)
  exact (IsLocalRing.ResidueField.algebraMap_residue (S := D) x).trans
    (congrArg (fun f : R →+* D => residue D (f x)) hB)

end
end BiranII.NativeOriginalFiniteDvrResidueReadback
