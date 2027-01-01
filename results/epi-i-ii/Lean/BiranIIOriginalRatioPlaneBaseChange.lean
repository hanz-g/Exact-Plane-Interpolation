import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Literal relative τ-ratio plane after change of coefficients, and its
graph. Neither the coefficient map nor the ordered pair of slopes is changed. -/
namespace BiranII.OriginalRatioPlaneBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
attribute [local instance] MvPolynomial.algebraMvPolynomial
set_option autoImplicit false
noncomputable section
universe u

variable {k S : Type u} [CommRing k] [CommRing S]
variable (f : Polynomial k →+* S)
local notation "B" => Polynomial k
local notation "Q" => MvPolynomial (Fin 2) (Polynomial k)
local notation "P" => MvPolynomial (Fin 2) S

theorem actual_original_ratio_plane_coefficient_cartesian :
    IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) f)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : S →+* P)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : B →+* Q)))
      (Spec.map (CommRingCat.ofHom f)) := by
  let _ : Algebra B S := f.toAlgebra
  have H := CommRingCat.isPushout_of_isPushout B S Q P
  have H' : IsPushout (CommRingCat.ofHom f)
      (CommRingCat.ofHom (MvPolynomial.C : B →+* Q))
      (CommRingCat.ofHom (MvPolynomial.C : S →+* P))
      (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) f)) := by
    have hMap : (MvPolynomial.map (σ := Fin 2) f : Q →+* P) =
        AddMonoidAlgebra.mapRingHom (Fin 2 →₀ ℕ) f := rfl
    rw [hMap]
    simpa only [MvPolynomial.algebraMap_def, MvPolynomial.algebraMap_eq,
      RingHom.algebraMap_toAlgebra] using H
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ H').flip

theorem actual_original_ratio_plane_graph_composition (slope : Fin 2 → S) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.eval slope : P →+* S)) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) f)) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom f slope)) := by
  let a : CommRingCat.of Q ⟶ CommRingCat.of P := CommRingCat.ofHom (MvPolynomial.map f)
  let b : CommRingCat.of P ⟶ CommRingCat.of S := CommRingCat.ofHom (MvPolynomial.eval slope)
  let c : CommRingCat.of Q ⟶ CommRingCat.of S := CommRingCat.ofHom (MvPolynomial.eval₂Hom f slope)
  have h : a ≫ b = c := CommRingCat.hom_ext (MvPolynomial.eval_comp_map f slope)
  exact (Spec.map_comp a b).symm.trans (congrArg Spec.map h)

theorem actual_original_ratio_plane_graph_closed (slope : Fin 2 → S) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (MvPolynomial.eval slope : P →+* S))) :=
  IsClosedImmersion.spec_of_surjective _ (fun s => ⟨MvPolynomial.C s, MvPolynomial.eval_C s⟩)

end
end BiranII.OriginalRatioPlaneBaseChange
