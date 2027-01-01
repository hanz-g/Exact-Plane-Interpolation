import EPIPaperIOriginalX0PulledFrameMate

/-! The actual native module unit on subopens of the true off-center arm.
It is locally invertible if the scheme restriction of the given projection
is an iso. No second morphism, no frame on the off-arm, and no basis premise
is introduced. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalNativeOffOpenUnit

universe u

private theorem restriction_unit_app_isIso_of_le {Z X : Scheme.{u}} (j : Z ⟶ X)
    [IsOpenImmersion j] (M : X.Modules) (U : X.Opens) (hU : U ≤ j.opensRange) :
    IsIso (((restrictAdjunction j).unit.app M).app U) := by
  have hImage : j ''ᵁ (j ⁻¹ᵁ U) = U :=
    (j.image_preimage_eq_opensRange_inf U).trans (inf_eq_right.mpr hU)
  have hPath : homOfLE (j.image_preimage_le U) = eqToHom hImage := Subsingleton.elim _ _
  rw [restrictAdjunction_unit_app_app, hPath, eqToHom_op]
  exact Functor.map_isIso _ _

private theorem bijective_of_postcomp {A B C : Type*} (f : A → B) (g : B → C)
    (hg : Function.Bijective g) (h : Function.Bijective (g ∘ f)) :
    Function.Bijective f := by
  constructor
  · intro x y hxy
    exact h.1 (congrArg g hxy)
  · intro b
    obtain ⟨a, ha⟩ := h.2 (g b)
    exact ⟨a, hg.1 ha⟩

/-- Compare the actual composite pullback-and-restriction unit with the
restriction unit for the open composite using the same right adjoint. -/
private theorem composite_unit_app_isIso {Z Y X : Scheme.{u}} (π : Y ⟶ X) (j : Z ⟶ Y)
    [IsOpenImmersion j] [IsOpenImmersion (j ≫ π)]
    (M : X.Modules) (U : X.Opens) (hU : U ≤ (j ≫ π).opensRange) :
    IsIso ((((pullbackPushforwardAdjunction π).comp (restrictAdjunction j)).unit.app M).app U) := by
  let G := pushforward j ⋙ pushforward π
  let A := (pullbackPushforwardAdjunction π).comp (restrictAdjunction j)
  let B := restrictAdjunction (j ≫ π)
  let R : pushforward (j ≫ π) ≅ G := (pushforwardComp j π).symm
  let C := B.ofNatIsoRight R
  let e := A.leftAdjointUniq C
  let N := M.restrict (j ≫ π)
  let b := G.map (e.hom.app M)
  let r := R.hom.app N
  have he : A.unit.app M ≫ b = B.unit.app M ≫ r :=
    (A.homEquiv_unit M N (e.hom.app M)).symm.trans
      ((Adjunction.homEquiv_leftAdjointUniq_hom_app A C M).trans
        ((C.homEquiv_id M).symm.trans
          ((Adjunction.homEquiv_ofNatIsoRight_apply B R (𝟙 _)).trans
            (congrArg (fun k => k ≫ R.hom.app _) (B.homEquiv_id M)))))
  have hb : IsIso b := by dsimp only [b]; infer_instance
  have hr : IsIso r := by dsimp only [r]; infer_instance
  have hbU := (Scheme.Modules.Hom.isIso_iff_isIso_app.mp hb) U
  have hrU := (Scheme.Modules.Hom.isIso_iff_isIso_app.mp hr) U
  have hB := restriction_unit_app_isIso_of_le (j ≫ π) M U hU
  have hAt : (A.unit.app M).app U ≫ b.app U = (B.unit.app M).app U ≫ r.app U := by
    simpa only [Scheme.Modules.Hom.comp_app] using
      (congrArg (fun k : M ⟶ G.obj N => k.app U) he)
  let _ : IsIso ((A.unit.app M).app U ≫ b.app U) := by
    rw [hAt]
    exact CategoryTheory.IsIso.comp_isIso' hB hrU
  apply (ConcreteCategory.isIso_iff_bijective _).2
  let _ : IsIso (b.app U) := hbU
  let a := (A.unit.app M).app U
  have hFunction : ((a ≫ b.app U) : Γ(M, U) → Γ(N, j ⁻¹ᵁ (π ⁻¹ᵁ U))) =
      b.app U ∘ a :=
    funext (ConcreteCategory.comp_apply a (b.app U))
  have hBoth : Function.Bijective (b.app U ∘ a) :=
    Eq.mp (congrArg (fun f => Function.Bijective f) hFunction)
      (ConcreteCategory.bijective_of_isIso (a ≫ b.app U))
  exact bijective_of_postcomp a (b.app U)
    (ConcreteCategory.bijective_of_isIso (b.app U)) hBoth

/-- The same adjunction unit is bijective on every subopen of the actual
base open over which π itself restricts to an isomorphism. -/
theorem native_pullback_unit_app_bijective_on_isomorphic_open
    {Y X : Scheme.{u}} (π : Y ⟶ X) (V : X.Opens)
    (hOff : IsIso (π.resLE V (π ⁻¹ᵁ V) le_rfl))
    (M : X.Modules) (U : X.Opens) (hU : U ≤ V) :
    Function.Bijective (((pullbackPushforwardAdjunction π).unit.app M).app U) := by
  let W := π ⁻¹ᵁ V
  let f := π.resLE V W le_rfl
  let j := W.ι
  let i := V.ι
  let g := j ≫ π
  let _ : IsIso f := hOff
  have hG : f ≫ i = g := π.resLE_comp_ι le_rfl
  let _ : IsOpenImmersion g := by
    exact Eq.mp (congrArg (fun h : W.toScheme ⟶ X => IsOpenImmersion h) hG)
      (inferInstance : IsOpenImmersion (f ≫ i))
  have hRange' : (f ≫ i).opensRange = V :=
    (Scheme.Hom.opensRange_comp_of_isIso f i).trans V.opensRange_ι
  have hRange : g.opensRange = V := by
    apply TopologicalSpace.Opens.ext
    change Set.range g = (V : Set X)
    exact (congrArg (fun h : W.toScheme ⟶ X => Set.range h) hG).symm.trans
      (congrArg (fun U₀ : X.Opens => (U₀ : Set X)) hRange')
  have hComp := composite_unit_app_isIso π j M U (hU.trans hRange.ge)
  let A := (pullbackPushforwardAdjunction π).comp (restrictAdjunction j)
  let L := (pullback π).obj M
  let N := L.restrict j
  let P := π ⁻¹ᵁ U
  let η := ((pullbackPushforwardAdjunction π).unit.app M).app U
  let β := ((restrictAdjunction j).unit.app L).app P
  let _ : IsIso β := restriction_unit_app_isIso_of_le j L P
    ((π.preimage_mono hU).trans W.opensRange_ι.ge)
  let _ : IsIso ((A.unit.app M).app U) := hComp
  have hCmp : ((A.unit.app M).app U : Γ(M, U) → Γ(N, j ⁻¹ᵁ P)) = β ∘ η := by
    funext s
    exact congrArg (fun k : M ⟶ (pushforward j ⋙ pushforward π).obj N => k.app U s)
      (Adjunction.comp_unit_app (pullbackPushforwardAdjunction π) (restrictAdjunction j) M)
  have hBoth : Function.Bijective (β ∘ η) :=
    Eq.mp (congrArg (fun f => Function.Bijective f) hCmp)
      (ConcreteCategory.bijective_of_isIso ((A.unit.app M).app U))
  exact bijective_of_postcomp η β (ConcreteCategory.bijective_of_isIso β) hBoth

end EPIPaperI.OriginalNativeOffOpenUnit
