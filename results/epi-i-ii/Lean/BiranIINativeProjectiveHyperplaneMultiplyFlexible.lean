/- Actual labelled hyperplane multiplication, adapted from pinned TauCeti
TwistingSheaf.MulSection (Apache-2.0); no projective line-bundle class. -/
import EPIThinProjTwistLocalFrame
import BiranIIProjectiveLabelledHyperplaneAwayKernel

namespace BiranII.NativeProjectiveHyperplaneMultiplyFlexible
open CategoryTheory AlgebraicGeometry HomogeneousLocalization TopologicalSpace Opposite
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v
variable {σ : Type v} {k : Type (max u v)} [Field k]
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "P" => (Proj G)

def nativeProjectiveHyperplaneMultiply (a : σ) :
    Proj.twistingSheaf G (-1) ⟶ Proj.twistingSheaf G 0 where
  val.app U := ModuleCat.ofHom (X := (Proj.twistingSheaf G (-1)).val.obj U)
    (Y := (Proj.twistingSheaf G 0).val.obj U)
    ((Proj.twistingSheaf.mul G U.unop (-1) 1).flip
      (Proj.toTwistingSheaf G (n := (1 : ℤ)) (j := 1) rfl U.unop
        ⟨MvPolynomial.X a, MvPolynomial.X_mem_homogeneousSubmodule a⟩))
  val.naturality _ := rfl

def nativeProjectiveHyperplaneToStructure (a : σ) :
    Proj.twistingSheaf G (-1) ⟶ SheafOfModules.unit (Proj G).ringCatSheaf :=
  nativeProjectiveHyperplaneMultiply (k := k) a ≫ (Proj.unitIsoTwistingSheafZero G).inv

def nativeProjectiveHyperplaneCoeff (a b : σ) : Γ(P, Proj.basicOpen G (MvPolynomial.X b)) :=
  Proj.awayToSection G (MvPolynomial.X b) (TauCeti.MvPolynomial.awayXRatio (R := k) b a)

theorem actual_native_projective_hyperplane_multiply_pivot (a b : σ) :
    let U := Proj.basicOpen G (MvPolynomial.X b)
    let z := Proj.twistingSheaf.epiThinChartGenerator (-1) (MvPolynomial.X b)
      (MvPolynomial.X_mem_homogeneousSubmodule b) U le_rfl
    (nativeProjectiveHyperplaneMultiply (k := k) a).app U z =
      Proj.sectionsLinearEquivTwistingSheafZero G U (nativeProjectiveHyperplaneCoeff (k := k) a b) := by
  intro U z
  apply Proj.twistingSheaf.ext
  intro x
  let := x.val.isPrime
  change (Proj.twistingSheaf.mul G U (-1) 1 z
    (Proj.toTwistingSheaf G (n := (1 : ℤ)) (j := 1) rfl U
      ⟨MvPolynomial.X a, MvPolynomial.X_mem_homogeneousSubmodule a⟩)).val x = _
  rw [Proj.sectionsLinearEquivTwistingSheafZero_apply_apply, Proj.twistingSheaf.mul_apply]
  dsimp only [z,nativeProjectiveHyperplaneCoeff]
  rw [Proj.twistingSheaf.epiThinChartGenerator_apply, Proj.toTwistingSheaf_apply_apply,
    TauCeti.MvPolynomial.awayXRatio_def, Proj.val_awayToSection_mk_apply, Localization.mk_mul]
  simp

theorem actual_native_projective_hyperplane_structure_pivot (a b : σ) :
    let U := Proj.basicOpen G (MvPolynomial.X b)
    let z := Proj.twistingSheaf.epiThinChartGenerator (-1) (MvPolynomial.X b)
      (MvPolynomial.X_mem_homogeneousSubmodule b) U le_rfl
    Scheme.Modules.Hom.app (nativeProjectiveHyperplaneToStructure (k := k) a) U z =
      nativeProjectiveHyperplaneCoeff (k := k) a b := by
  intro U z
  change Scheme.Modules.Hom.app (Proj.unitIsoTwistingSheafZero G).inv U
    ((nativeProjectiveHyperplaneMultiply (k := k) a).app U z) = _
  rw [actual_native_projective_hyperplane_multiply_pivot a b,
    Proj.unitIsoTwistingSheafZero_inv_app_apply, LinearEquiv.symm_apply_apply]

theorem actual_native_projective_hyperplane_structure_subopen (a b : σ)
    (V : (Proj G).Opens) (hV : V ≤ Proj.basicOpen G (MvPolynomial.X b)) :
    Scheme.Modules.Hom.app (nativeProjectiveHyperplaneToStructure (k := k) a) V
      (Proj.twistingSheaf.epiThinChartGenerator (-1) (MvPolynomial.X b)
        (MvPolynomial.X_mem_homogeneousSubmodule b) V hV) =
      (Proj G).presheaf.map (homOfLE hV).op (nativeProjectiveHyperplaneCoeff (k := k) a b) := by
  let U := Proj.basicOpen G (MvPolynomial.X b)
  let j : V ⟶ U := homOfLE hV
  let z := Proj.twistingSheaf.epiThinChartGenerator (-1) (MvPolynomial.X b)
    (MvPolynomial.X_mem_homogeneousSubmodule b) U le_rfl
  let f := nativeProjectiveHyperplaneToStructure (k := k) a
  have h := ConcreteCategory.congr_hom ((Scheme.Modules.Hom.mapPresheaf f).naturality j.op) z
  change Scheme.Modules.Hom.app f V ((Proj.twistingSheaf G (-1)).presheaf.map j.op z) =
    (Proj G).presheaf.map j.op (Scheme.Modules.Hom.app f U z) at h
  dsimp only [z] at h
  rw [Proj.twistingSheaf.res_epiThinChartGenerator] at h
  exact h.trans (congrArg ((Proj G).presheaf.map j.op)
    (actual_native_projective_hyperplane_structure_pivot (k := k) a b))
end
end BiranII.NativeProjectiveHyperplaneMultiplyFlexible
