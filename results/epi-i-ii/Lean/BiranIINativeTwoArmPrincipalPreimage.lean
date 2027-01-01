import Mathlib.AlgebraicGeometry.AffineScheme

/-! Principal refinement of the two actual source opens over one base open.
In particular the smaller overlap is the literal principal restriction
of the same larger overlap, with the same base coefficient. -/
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace BiranII.NativeTwoArmPrincipalPreimage
universe u
set_option autoImplicit false

theorem actual_native_two_arm_principal_preimage
    {X Y : Scheme.{u}} (p : X ⟶ Y) (D : Y.Opens) (s : Γ(Y,D))
    (U V : X.Opens) (hu : U ≤ p ⁻¹ᵁ D) (hv : V ≤ p ⁻¹ᵁ D)
    (hCover : U ⊔ V = p ⁻¹ᵁ D) :
    let W := U ⊓ V
    let a := p.appLE D U hu s
    let b := p.appLE D V hv s
    let c := p.appLE D W (inf_le_left.trans hu) s
    X.basicOpen a ⊔ X.basicOpen b = p ⁻¹ᵁ (Y.basicOpen s) ∧
      (X.basicOpen c = X.basicOpen a ⊓ X.basicOpen b) ∧
      X.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op a = c ∧
      X.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op b = c := by
  intro W a b c
  have hU : X.basicOpen a = U ⊓ p ⁻¹ᵁ (Y.basicOpen s) := Scheme.basicOpen_appLE p U D hu s
  have hV : X.basicOpen b = V ⊓ p ⁻¹ᵁ (Y.basicOpen s) := Scheme.basicOpen_appLE p V D hv s
  have hW : X.basicOpen c = (U ⊓ V) ⊓ p ⁻¹ᵁ (Y.basicOpen s) :=
    Scheme.basicOpen_appLE p W D (inf_le_left.trans hu) s
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ = (U ⊔ V) ⊓ p ⁻¹ᵁ (Y.basicOpen s) := by
        rw [hU,hV]
        ext x
        exact ⟨fun h => h.elim (fun z => ⟨Or.inl z.1,z.2⟩)
            (fun z => ⟨Or.inr z.1,z.2⟩),
          fun h => h.1.elim (fun z => Or.inl ⟨z,h.2⟩) (fun z => Or.inr ⟨z,h.2⟩)⟩
      _ = _ := by
        rw [hCover]
        exact inf_eq_right.mpr (show p ⁻¹ᵁ (Y.basicOpen s) ≤ p ⁻¹ᵁ D from
          fun _ h => Y.basicOpen_le s h)
  · rw [hU,hV,hW]
    ext x
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩,
      fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩⟩
  · exact ConcreteCategory.congr_hom (p.appLE_map hu (homOfLE (inf_le_left : W ≤ U)).op) s
  · exact ConcreteCategory.congr_hom (p.appLE_map hv (homOfLE (inf_le_right : W ≤ V)).op) s

end BiranII.NativeTwoArmPrincipalPreimage
