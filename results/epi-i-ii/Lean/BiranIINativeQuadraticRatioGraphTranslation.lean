import V04PointJetTranslation
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! Translate the target of the ACTUAL selected ratio chart only.
Its source, section and original chart inclusion are unchanged.
The drift t·b is subtracted from the ratio variable, restoring the
constant prescribed graph; this translation is identity over the
actual parameter cut. -/
namespace BiranII.NativeQuadraticRatioGraphTranslation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MvPolynomial
open PlanarI.V04.PointJet
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]
local notation "P" => MvPolynomial (Fin 2) R
local notation "S" => Spec (CommRingCat.of R)
local notation "Q" => Spec (CommRingCat.of P)

def nativeQuadraticRatioTranslation (t : R) (b : Fin 2 → R) : Q ≅ Q :=
  Scheme.Spec.mapIso ((translate (fun j => -(t*b j))).toRingEquiv.toCommRingCatIso.op)

theorem native_quadratic_ratio_translation_eval
    (q b : Fin 2 → R) (t : R) :
    (MvPolynomial.eval (fun j => q j+t*b j)).comp
      (translate (fun j => -(t*b j))).toRingEquiv.toRingHom =
        MvPolynomial.eval q := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change MvPolynomial.eval (fun j => q j+t*b j)
      (translate (fun j => -(t*b j)) (MvPolynomial.C c)) =
        MvPolynomial.eval q (MvPolynomial.C c)
    simp only [translate_C,MvPolynomial.eval_C]
  · intro j
    change MvPolynomial.eval (fun i => q i+t*b i)
      (translate (fun i => -(t*b i)) (MvPolynomial.X j)) =
        MvPolynomial.eval q (MvPolynomial.X j)
    simp only [translate_X,map_add,MvPolynomial.eval_X,MvPolynomial.eval_C]
    exact add_neg_cancel_right _ _

theorem native_quadratic_ratio_translation_on_parameter_cut
    (t : R) (b : Fin 2 → R) :
    let J := Ideal.span ({t} : Set R)
    (MvPolynomial.map (σ := Fin 2) (Ideal.Quotient.mk J)).comp
      (translate (fun j => -(t*b j))).toRingEquiv.toRingHom =
        MvPolynomial.map (σ := Fin 2) (Ideal.Quotient.mk J) := by
  intro J
  have ht : Ideal.Quotient.mk J t = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  apply MvPolynomial.ringHom_ext
  · intro c
    change MvPolynomial.map (Ideal.Quotient.mk J)
      (translate (fun j => -(t*b j)) (MvPolynomial.C c)) =
        MvPolynomial.map (Ideal.Quotient.mk J) (MvPolynomial.C c)
    rw [translate_C]
  · intro j
    change MvPolynomial.map (Ideal.Quotient.mk J)
      (translate (fun i => -(t*b i)) (MvPolynomial.X j)) =
        MvPolynomial.map (Ideal.Quotient.mk J) (MvPolynomial.X j)
    simp only [translate_X,map_add,MvPolynomial.map_X,MvPolynomial.map_C,map_neg,
      map_mul,ht,zero_mul,neg_zero,map_zero,add_zero]

theorem actual_native_quadratic_ratio_graph_translate_target
    (t : R) (q b : Fin 2 → R)
    (U : Scheme.{u}) (s : S ⟶ U) (eta : U ⟶ Q)
    [Etale eta] [Flat eta]
    (hGraph : IsPullback s (𝟙 S) eta
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun j => q j+t*b j)))))
    (v : U ⟶ S)
    (hBase : eta ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* P)) = v) :
    let e := nativeQuadraticRatioTranslation t b
    let eta' := eta ≫ e.hom
    IsPullback s (𝟙 S) eta' (Spec.map (CommRingCat.ofHom (MvPolynomial.eval q))) ∧
      eta' ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* P)) = v ∧
      Etale eta' ∧ Flat eta' := by
  intro e eta'
  let tr : P →+* P := (translate (fun j => -(t*b j))).toRingEquiv.toRingHom
  have he : e.hom = Spec.map (CommRingCat.ofHom tr) := rfl
  have hMoved : Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun j => q j+t*b j))) ≫
      e.hom = Spec.map (CommRingCat.ofHom (MvPolynomial.eval q)) := by
    rw [he,← Spec.map_comp,← CommRingCat.ofHom_comp]
    exact congrArg (fun f : P →+* R => Spec.map (CommRingCat.ofHom f))
      (native_quadratic_ratio_translation_eval q b t)
  have hC : tr.comp (MvPolynomial.C : R →+* P) = MvPolynomial.C := by
    apply RingHom.ext
    intro c
    exact translate_C _ c
  have heBase : e.hom ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* P)) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* P)) := by
    rw [he,← Spec.map_comp,← CommRingCat.ofHom_comp,hC]
  have hTranslate : IsPullback s (𝟙 S) eta' (Spec.map (CommRingCat.ofHom (MvPolynomial.eval q))) := by
    refine hGraph.of_iso (Iso.refl S) (Iso.refl U) (Iso.refl S) e ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
    · simp only [Iso.refl_hom,Category.comp_id]
    · rw [Iso.refl_hom,Category.id_comp]
    · simpa only [Iso.refl_hom,Category.id_comp] using hMoved
  have hOver : eta' ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* P)) = v := by
    calc
      _ = eta ≫ (e.hom ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* P))) :=
        Category.assoc _ _ _
      _ = v := (congrArg (eta ≫ ·) heBase).trans hBase
  refine ⟨hTranslate,hOver,?_,?_⟩
  · change Etale (eta ≫ e.hom)
    infer_instance
  · change Flat (eta ≫ e.hom)
    infer_instance

end
end BiranII.NativeQuadraticRatioGraphTranslation
