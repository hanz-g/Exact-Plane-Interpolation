import EPIPaperICriticalProperRelativeTwistFrameMate

/-! Read the two exact adjunction composites through actual section carriers.
Cancellation is at the level of functions of sections; no transported
morphism instance or Zariski descent premise is synthesized. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalProperRelativeNativeCompositeUnitSection
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameMate

set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (π : Y ⟶ PlaneProj R)
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem restriction_isIso_of_le {Z X : Scheme.{u}} (j : Z ⟶ X)
    [IsOpenImmersion j] (L : X.Modules) (V : X.Opens) (hV : V ≤ j.opensRange) :
    IsIso (((restrictAdjunction j).unit.app L).app V) := by
  have hi : j ''ᵁ (j ⁻¹ᵁ V) = V :=
    (j.image_preimage_eq_opensRange_inf V).trans (inf_eq_right.mpr hV)
  have hh : homOfLE (j.image_preimage_le V) = eqToHom hi := Subsingleton.elim _ _
  rw [restrictAdjunction_unit_app_app, hh, eqToHom_op]
  exact Functor.map_isIso _ _

private theorem postcompose_iso_iff {X A B : AddCommGrpCat.{u}}
    (f : X ⟶ A) (g : A ⟶ B) (h : X ⟶ B)
    (hg : IsIso g) (hh : (fun s : X => h.hom s) = g.hom ∘ f.hom) :
    IsIso h ↔ IsIso f := by
  have hgb : Function.Bijective g.hom := (ConcreteCategory.isIso_iff_bijective g).mp hg
  exact (ConcreteCategory.isIso_iff_bijective h).trans
    ((Eq.to_iff (congrArg (fun a : X → B => Function.Bijective a) hh)).trans
      ((Function.Bijective.of_comp_iff' hgb f.hom).trans
        (ConcreteCategory.isIso_iff_bijective f).symm))

private theorem precompose_iso_iff {X A B : AddCommGrpCat.{u}}
    (f : X ⟶ A) (g : A ⟶ B) (h : X ⟶ B)
    (hf : IsIso f) (hh : (fun s : X => h.hom s) = g.hom ∘ f.hom) :
    IsIso h ↔ IsIso g := by
  have hfb : Function.Bijective f.hom := (ConcreteCategory.isIso_iff_bijective f).mp hf
  exact (ConcreteCategory.isIso_iff_bijective h).trans
    ((Eq.to_iff (congrArg (fun a : X → B => Function.Bijective a) hh)).trans
      ((Function.Bijective.of_comp_iff g.hom hfb).trans
        (ConcreteCategory.isIso_iff_bijective g).symm))

theorem original_X0_upstairs_composite_unit_isIso_iff (L : (PlaneProj R).Modules) :
    IsIso (((upstairsAdj π).unit.app L).app (XZeroOpen R)) ↔
      IsIso (((pullbackPushforwardAdjunction π).unit.app L).app (XZeroOpen R)) := by
  let U := XZeroOpen R
  let V := π ⁻¹ᵁ U
  let j := V.ι
  let M := (Scheme.Modules.pullback π).obj L
  let η : Γ(L,U) ⟶ Γ(M,V) := ((pullbackPushforwardAdjunction π).unit.app L).app U
  let γ : Γ(M,V) ⟶ Γ(M.restrict j,j ⁻¹ᵁ V) := ((restrictAdjunction j).unit.app M).app V
  let a : Γ(L,U) ⟶ Γ(M.restrict j,j ⁻¹ᵁ V) := ((upstairsAdj π).unit.app L).app U
  have hγ : IsIso γ := restriction_isIso_of_le j M V (Scheme.Opens.opensRange_ι V).ge
  have ha : (fun s : Γ(L,U) => a.hom s) = γ.hom ∘ η.hom := by
    funext s
    exact actualOpenCompositeUnit_app π L U s
  exact postcompose_iso_iff η γ a hγ ha

theorem original_X0_base_composite_unit_isIso_iff (L : (PlaneProj R).Modules) :
    let U := XZeroOpen R
    IsIso (((baseAdj π).unit.app L).app U) ↔
      IsIso (((pullbackPushforwardAdjunction (originalRelativeOpenFactor π)).unit.app
        (L.restrict U.ι)).app (U.ι ⁻¹ᵁ U)) := by
  let U := XZeroOpen R
  let i := U.ι
  let T := i ⁻¹ᵁ U
  let f := originalRelativeOpenFactor π
  let A := L.restrict i
  let N := (Scheme.Modules.pullback f).obj A
  let α : Γ(L,U) ⟶ Γ(A,T) := ((restrictAdjunction i).unit.app L).app U
  let β : Γ(A,T) ⟶ Γ(N,f ⁻¹ᵁ T) := ((pullbackPushforwardAdjunction f).unit.app A).app T
  let b : Γ(L,U) ⟶ Γ(N,f ⁻¹ᵁ T) := ((baseAdj π).unit.app L).app U
  have hα : IsIso α := restriction_isIso_of_le i L U (Scheme.Opens.opensRange_ι U).ge
  have hb : (fun s : Γ(L,U) => b.hom s) = β.hom ∘ α.hom := by
    funext s
    exact congrArg (fun g : L ⟶ (baseRight π).obj N => (g.app U).hom s)
      (Adjunction.comp_unit_app (restrictAdjunction i) (pullbackPushforwardAdjunction f) L)
  exact precompose_iso_iff α β b hα hb

end EPIPaperI.CriticalProperRelativeNativeCompositeUnitSection
