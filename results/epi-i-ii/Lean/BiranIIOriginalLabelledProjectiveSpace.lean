import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The actual labels x,y,τ on the project's projective plane are
the ordinary three variables, with τ last, and the surviving labels
of the literal τ-hyperplane are the ordinary two variables. -/
namespace BiranII.OriginalLabelledProjectiveSpace
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

attribute [local instance] MvPolynomial.gradedAlgebra

def labelledProjectiveRename {σ δ : Type v} (k : Type (max u v)) [CommRing k] (e : σ ≃ δ) :
    MvPolynomial.homogeneousSubmodule σ k →+*ᵍ MvPolynomial.homogeneousSubmodule δ k where
  toRingHom := (MvPolynomial.rename e).toRingHom
  map_mem := by
    intro n p hp
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (MvPolynomial.IsHomogeneous.rename_isHomogeneous ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp))

private theorem labelledProjectiveRename_rightInverse {σ δ : Type v}
    (k : Type (max u v)) [CommRing k] (e : σ ≃ δ) :
    Function.RightInverse (labelledProjectiveRename k e) (labelledProjectiveRename k e.symm) := by
  intro p
  change (MvPolynomial.renameEquiv k e).symm ((MvPolynomial.renameEquiv k e) p) = p
  exact (MvPolynomial.renameEquiv k e).symm_apply_apply p

private theorem labelledProjectiveRename_leftInverse {σ δ : Type v}
    (k : Type (max u v)) [CommRing k] (e : σ ≃ δ) :
    Function.LeftInverse (labelledProjectiveRename k e) (labelledProjectiveRename k e.symm) := by
  intro p
  change (MvPolynomial.renameEquiv k e) ((MvPolynomial.renameEquiv k e).symm p) = p
  exact (MvPolynomial.renameEquiv k e).apply_symm_apply p

def labelledProjectiveIso {σ δ : Type v} (k : Type (max u v)) [CommRing k] (e : σ ≃ δ) :
    Proj (MvPolynomial.homogeneousSubmodule σ k) ≅
      Proj (MvPolynomial.homogeneousSubmodule δ k) :=
  Proj.mapIso (labelledProjectiveRename k e.symm) (labelledProjectiveRename k e)
    (labelledProjectiveRename_rightInverse k e) (labelledProjectiveRename_leftInverse k e)

theorem labelled_projective_iso_hom {σ δ : Type v} (k : Type (max u v)) [CommRing k] (e : σ ≃ δ)
    (h : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ k) ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule δ k)).map
        (labelledProjectiveRename k e.symm)) :
    (labelledProjectiveIso k e).hom = Proj.map (labelledProjectiveRename k e.symm) h := rfl

theorem labelled_projective_iso_preimage {σ δ : Type v} (k : Type (max u v)) [CommRing k]
    (e : σ ≃ δ) (a : σ) :
    (labelledProjectiveIso k e).hom ⁻¹ᵁ
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule δ k) (MvPolynomial.X (e a))) =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X a) := by
  rw [labelled_projective_iso_hom k e
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (labelledProjectiveRename_rightInverse k e).surjective),
    Proj.map_preimage_basicOpen]
  change Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ k)
    (MvPolynomial.rename e.symm (MvPolynomial.X (e a))) = _
  rw [MvPolynomial.rename_X, e.symm_apply_apply]

theorem labelled_projective_iso_over_ground {σ δ : Type v} (k : Type (max u v)) [CommRing k]
    (e : σ ≃ δ) :
    (labelledProjectiveIso k e).hom ≫
      Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule δ k) =
      Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule σ k) := by
  rw [labelled_projective_iso_hom k e
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (labelledProjectiveRename_rightInverse k e).surjective)]
  apply Proj.map_toSpecCoeff
  intro r
  apply Subtype.ext
  change MvPolynomial.rename e.symm
      ((algebraMap k (MvPolynomial.homogeneousSubmodule δ k 0) r) : MvPolynomial δ k) =
    ((algebraMap k (MvPolynomial.homogeneousSubmodule σ k 0) r) : MvPolynomial σ k)
  rw [SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap]
  exact (MvPolynomial.rename e.symm).commutes r

def originalPlaneLabelEquiv : Option (Fin 2) ≃ Fin 3 :=
  (finSuccEquivLast (n := 2)).symm

def originalHyperplaneLabelEquiv : {j : Option (Fin 2) // j ≠ none} ≃ Fin 2 where
  toFun
    | ⟨none, h⟩ => False.elim (h rfl)
    | ⟨some a, _⟩ => a
  invFun a := ⟨some a, Option.some_ne_none a⟩
  left_inv := by
    rintro ⟨a, ha⟩
    cases a with
    | none => exact False.elim (ha rfl)
    | some a => rfl
  right_inv _ := rfl

theorem original_plane_parameter_label : originalPlaneLabelEquiv none = Fin.last 2 :=
  finSuccEquivLast_symm_none

theorem original_plane_axis_label (a : Fin 2) :
    originalPlaneLabelEquiv (some a) = Fin.castSucc a :=
  finSuccEquivLast_symm_some a

theorem original_hyperplane_axis_label (a : Fin 2) :
    originalHyperplaneLabelEquiv ⟨some a, Option.some_ne_none a⟩ = a := rfl

def originalPlaneOrdinaryProjectiveIso (k : Type u) [CommRing k] :
    Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k) :=
  labelledProjectiveIso k originalPlaneLabelEquiv

def originalHyperplaneOrdinaryProjectiveIso (k : Type u) [CommRing k] :
    Proj (MvPolynomial.homogeneousSubmodule {j : Option (Fin 2) // j ≠ none} k) ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k) :=
  labelledProjectiveIso k originalHyperplaneLabelEquiv

end
end BiranII.OriginalLabelledProjectiveSpace
