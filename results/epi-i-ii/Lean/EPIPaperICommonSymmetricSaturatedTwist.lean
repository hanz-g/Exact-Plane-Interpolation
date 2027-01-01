import EPIPaperICommonSymmetricSaturatedTransfer

/-! Transport of jet conditions along a change of the twisting line, with no condition on the profile -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {D M L : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]


open TauCeti.AlgebraicGeometry.Scheme.Modules

theorem coordinates_twist (g : T ≅ W) (h : IsAffineOpen U) (b : Pair V U)
    (l : LineFrame W U) (s : Γ(symPow V m ⊗ T,⊤)) :
    coords h b l ((symPow V m ◁ g.hom).app ⊤ s) = coords h b (l.via g.symm) s := by
  apply (LinearEquiv.symm_apply_eq (localForm h b l m)).mpr
  rw [← Hom.naturality_apply,← reconstruct h b (l.via g.symm) s]
  change (symPow V m ◁ g.hom).app U (frame V h _ m _) = frame V h l m _
  rw [frame_eq,whiskerLeft_app_tmulRight,frame_eq]
  have d : g.hom.app U (l.via g.symm).section₀ = l.section₀ := by
    change (g.inv ≫ g.hom).app U _ = _
    rw [Iso.inv_hom_id]
    rfl
  rw [d]
  rfl

theorem weighted_twist (g : T ≅ W) {I : X.IdealSheafData} {u₀ : ℕ → ℕ}
    {s : Γ(symPow V m ⊗ T,⊤)} (p : s ∈ weighted j q I u₀ m T) :
    (symPow V m ◁ g.hom).app ⊤ s ∈ weighted j q I u₀ m W := by
  intro U h e b a l
  rw [coordinates_twist]
  exact p U h e b a (l.via g.symm)

theorem weighted_twist_bot (g : T ≅ W) {I : X.IdealSheafData} {u₀ : ℕ → ℕ}
    (p : weighted j q I u₀ m W = ⊥) : weighted j q I u₀ m T = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro s hs
  let e := ((sectionsFunctor (⊤ : X.Opens)).mapIso (symPow V m ◁ᵢ g)).toLinearEquiv
  exact e.injective (((Submodule.eq_bot_iff _).mp p _ (weighted_twist g hs)).trans
    (map_zero e).symm)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
