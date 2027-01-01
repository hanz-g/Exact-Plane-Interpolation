import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! Exactness of the actual open restriction and literal section lift
readback. This uses only the pinned sheaf/presheaf adjunctions, not
derived restriction or extension-by-zero cohomology. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

namespace BiranII.NativeOpenRestrictionExact
universe u
set_option autoImplicit false
noncomputable section

private def coefficientForRestriction {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] :
    X.ringCatSheaf ⟶ (j.opensFunctor.sheafPushforwardContinuous _ _ _).obj Y.ringCatSheaf :=
  letI α : X.presheaf ⟶ j.opensFunctor.op ⋙ Y.presheaf := { app W := (j.appIso W.unop).inv }
  ⟨Functor.whiskerRight α (forget₂ CommRingCat RingCat)⟩

theorem actual_native_open_restriction_shortExact
    {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (S : ShortComplex Y.Modules) (hS : S.ShortExact) :
    (S.map (Scheme.Modules.restrictFunctor j)).ShortExact := by
  let ψ := coefficientForRestriction j
  have hAdj : (Scheme.Modules.restrictFunctor j).IsRightAdjoint := by
    have := PresheafOfModules.instIsRightAdjointPushforward (F := j.opensFunctor) ψ.hom
    exact inferInstanceAs (SheafOfModules.pushforward ψ).IsRightAdjoint
  let _ : (Scheme.Modules.restrictFunctor j).IsRightAdjoint := hAdj
  let _ : (Scheme.Modules.restrictFunctor j).Additive :=
    (Scheme.Modules.restrictFunctor j).additive_of_preserves_binary_products
  exact hS.map_of_exact (Scheme.Modules.restrictFunctor j)

theorem actual_native_open_section_lift_readback
    {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] {M N : Y.Modules}
    (g : M ⟶ N) (U : Y.Opens) (hU : U ≤ j.opensRange)
    (h : Function.Surjective (((Scheme.Modules.restrictFunctor j).map g).app (j ⁻¹ᵁ U))) :
    Function.Surjective (g.app U) := by
  have he : j ''ᵁ j ⁻¹ᵁ U = U :=
    (j.image_preimage_eq_opensRange_inf U).trans (inf_eq_right.mpr hU)
  have h' : Function.Surjective (g.app (j ''ᵁ j ⁻¹ᵁ U)) := h
  exact (congrArg (fun W : Y.Opens => Function.Surjective (g.app W)) he).mp h'

end
end BiranII.NativeOpenRestrictionExact
