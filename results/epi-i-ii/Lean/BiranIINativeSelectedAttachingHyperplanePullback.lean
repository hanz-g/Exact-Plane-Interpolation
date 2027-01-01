import BiranIIOriginalFirstPrebaseAttachingProjectiveLine

/-! The actual canonical retained binary hyperplane, pulled back
through the actual selected plane isomorphism. Both arrows and
ground are fixed; the result is a true closed pullback, not just
the identification of supports. -/
namespace BiranII.NativeSelectedAttachingHyperplanePullback
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.ProjectiveLabelledHyperplaneClosed
open BiranII.PolynomialDeletePivot
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "GL" => (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)

theorem actual_native_attaching_hyperplane_ground :
    projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)) ≫ Proj.toSpecCoeff (R := k) GP =
      Proj.toSpecCoeff (R := k) GL := by
  unfold projectiveLabelledHyperplane
  apply Proj.map_toSpecCoeff
  intro c
  apply Subtype.ext
  change polynomialDeletePivot (k := k) (none : Option (Fin 2))
      ((algebraMap k (GP 0) c) : MvPolynomial (Option (Fin 2)) k) =
      ((algebraMap k (GL 0) c) : MvPolynomial {a : Option (Fin 2) // a ≠ none} k)
  rw [SetLike.GradeZero.coe_algebraMap,SetLike.GradeZero.coe_algebraMap]
  exact (polynomialDeletePivot (k := k) (none : Option (Fin 2))).commutes c

theorem actual_native_selected_attaching_hyperplane_pullback
    {E : Scheme.{u}} (w : E ⟶ Proj GP) [IsIso w] :
    let j : Proj GL ⟶ Proj GP := projectiveLabelledHyperplane (k := k) (none : Option (Fin 2))
    let D := j.ker.comap w
    ∃ e : D.subscheme ≅ Proj GL, IsPullback D.subschemeι e.hom w j := by
  intro j D
  let _ : IsClosedImmersion j := projective_labelled_hyperplane_isClosedImmersion (k := k) (none : Option (Fin 2))
  have hZero : D.comap D.subschemeι = ⊥ := by
    apply bot_unique
    refine (Scheme.IdealSheafData.le_map_iff_comap_le
      (I := (⊥ : D.subscheme.IdealSheafData)) (f := D.subschemeι) (J := D)).mp ?_
    rw [Scheme.IdealSheafData.map_bot,Scheme.IdealSheafData.ker_subschemeι]
  have hComap : j.ker.comap (D.subschemeι ≫ w) = ⊥ := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact hZero
  have hContain : j.ker ≤ (D.subschemeι ≫ w).ker := by
    let f : D.subscheme ⟶ Proj GP := D.subschemeι ≫ w
    have hf : j.ker ≤ (⊥ : D.subscheme.IdealSheafData).map f :=
      (Scheme.IdealSheafData.le_map_iff_comap_le
        (I := (⊥ : D.subscheme.IdealSheafData)) (f := f) (J := j.ker)).mpr hComap.le
    exact hf.trans (Scheme.IdealSheafData.map_bot f).le
  let r := IsClosedImmersion.lift j (D.subschemeι ≫ w) hContain
  have hr : r ≫ j = D.subschemeι ≫ w := IsClosedImmersion.lift_fac _ _ _
  have hκ : j.ker.comap w = D.subschemeι.ker := D.ker_subschemeι.symm
  have hR : IsPullback D.subschemeι r w j :=
    isPullback_of_isClosedImmersion D.subschemeι j r w hr.symm hκ
  let _ : IsIso r := hR.isIso_snd_of_isIso
  exact ⟨asIso r,hR⟩

end
end BiranII.NativeSelectedAttachingHyperplanePullback
