import TauCeti.AlgebraicGeometry.RelativeSpec.UniversalProperty
import TauCeti.AlgebraicGeometry.RelativeSpec.MorphismProperties
import TauCeti.AlgebraicGeometry.Morphisms.Contraction
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-! I, §7.1. Stein contraction. Properness, finiteness and the structure sheaf on every open. -/

namespace EPI.FastChain.Stein
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) [IsProper f]

section
/-! I, §7.1. A proper map factors through the relative spectrum of its algebra of functions. -/
abbrev model := f.pushforwardStructureAlgebra.relativeSpec

abbrev finiteMap : model f ⟶ Y := f.pushforwardStructureAlgebra.relativeSpecToBase

def contract : X ⟶ model f := CommMon.relativeSpecLift (𝟙 f.pushforwardStructureAlgebra)

@[reassoc]
theorem triangle : contract f ≫ finiteMap f = f :=
  CommMon.relativeSpecLift_relativeSpecToBase _

theorem finite [IsLocallyNoetherian Y] : IsFinite (finiteMap f) := by
  apply f.pushforwardStructureAlgebra.relativeSpec_finite_iff.mpr
  intro U a
  rw [← RingHom.finite_algebraMap]
  let e := f.pushforwardStructureAlgebraSectionsRingEquiv U
  have t : algebraMap Γ(Y,U) Γ(f.pushforwardStructureAlgebra.X,U) =
      e.symm.toRingHom.comp (f.app U).hom := by
    ext z
    rw [RingHom.comp_apply,RingEquiv.coe_toRingHom]
    dsimp only [e]
    rw [Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_symm_apply]
    exact f.pushforwardStructureAlgebra_algebraMap U z
  rw [t]
  exact (RingHom.Finite.of_surjective e.symm.toRingHom e.symm.surjective).comp
    (f.finite_app_of_isProper a)

theorem proper : IsProper (contract f) := by
  have : IsProper (contract f ≫ finiteMap f) := by rw [triangle];infer_instance
  exact IsProper.of_comp _ (finiteMap f)

theorem algebra :
    Scheme.Hom.pushforwardStructureAlgebraMap (contract f) (triangle f) =
      f.pushforwardStructureAlgebra.relativeSpecPushforwardIso.hom := by
  rw [← cancel_epi f.pushforwardStructureAlgebra.relativeSpecPushforwardIso.inv,
    Iso.inv_hom_id]
  exact CommMon.relativeSpecPushforwardIso_inv_pushforwardStructureAlgebraMap_relativeSpecLift
    (𝟙 f.pushforwardStructureAlgebra)
end

section
/-! I, §7.1. Functions on inverse images of opens on the base. -/
theorem on_base {p : X ⟶ Y} {q : Z ⟶ Y} (g : X ⟶ Z) (e : g ≫ q = p)
    [IsIso (Scheme.Hom.pushforwardStructureAlgebraMap g e)] (U : Y.Opens) :
    IsIso (g.app (q ⁻¹ᵁ U)) := by
  subst p
  let w := asIso (Scheme.Hom.pushforwardStructureAlgebraMap g (rfl : g ≫ q = _))
  let a := q.pushforwardStructureAlgebraSectionsRingEquiv U
  let b := (g ≫ q).pushforwardStructureAlgebraSectionsRingEquiv U
  let c := CommMon.sectionsAlgEquiv w U
  rw [ConcreteCategory.isIso_iff_bijective]
  refine Eq.mp (congrArg Function.Bijective (show (b ∘ c ∘ a.symm) = ⇑(g.app (q ⁻¹ᵁ U)) from ?_))
    (b.bijective.comp (c.bijective.comp a.symm.bijective))
  funext x
  dsimp only [Function.comp_apply, c, w]
  rw [CommMon.sectionsAlgEquiv_apply,asIso_hom,
    Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply]
  dsimp only [b,a]
  rw [RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (g.appLE_eq_app (U := q ⁻¹ᵁ U))) x
end

section
/-! I, §7.1. The Stein factor preserves the sheaf of functions on all opens. -/
theorem on_smaller (V U : Y.Opens) (a : IsAffineOpen V) (l : U ≤ V)
    (s : IsIso (f.app V)) : IsIso (f.app U) := by
  have : IsAffine V.toScheme := a
  have : IsIso (f ∣_ V).appTop := by
    rw [morphismRestrict_appTop]
    refine IsIso.comp_isIso' ?_ ?_
    · exact (show IsIso (f.app (V.ι ''ᵁ ⊤)) by rwa [V.ι_image_top])
    · apply Functor.map_isIso
  have : CompactSpace (f ⁻¹ᵁ V).toScheme :=
    isCompact_iff_compactSpace.mp (f.isCompact_preimage a.isCompact)
  have : QuasiSeparatedSpace (f ⁻¹ᵁ V).toScheme :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (f ⁻¹ᵁ V).isOpen).mp
      (f.isQuasiSeparated_preimage a.isQuasiSeparated)
  have : IsIso ((f ∣_ V).app (V.ι ⁻¹ᵁ U)) :=
    (f ∣_ V).isIso_app_of_isIso_appTop_of_isAffine _
  rw [morphismRestrict_app] at this
  have aux : IsIso (f.app (V.ι ''ᵁ V.ι ⁻¹ᵁ U)) := by
    refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ ?_ this
    apply Functor.map_isIso
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,inf_eq_right.mpr l] at aux
  exact aux

theorem contraction : IsContraction (contract f) where
  toIsProper := proper f
  isIso_app U := by
    let q := finiteMap f
    let ι := {UV : (model f).affineOpens × Y.affineOpens // (UV.1 : (model f).Opens) ≤ q ⁻¹ᵁ UV.2}
    refine (contract f).isIso_app_of_isBasis (B := fun i : ι ↦ i.val.1)
      q.isBasis_range_affineOpens_le_preimage (fun i ↦ ?_) U
    have : IsProper (contract f) := proper f
    have : IsIso (Scheme.Hom.pushforwardStructureAlgebraMap (contract f) (triangle f)) := by
      rw [algebra];infer_instance
    exact on_smaller _ _ _ (i.val.2.property.preimage q) i.property
      (on_base _ (triangle f) i.val.2)
end

end
end EPI.FastChain.Stein
