import EPIPaperICommonSymmetricCorrespondence

/-! An isomorphism of extensions fixing both ends preserves the vanishing test and the actual top subspace, not merely its dimension. -/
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
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

variable (K : Type u) [Field K] [X.Over (Spec (CommRingCat.of K))]
variable {V' : X.Modules} [V'.IsQuasicoherent] {j' : 𝟙_ X.Modules ⟶ V'} {q' : V' ⟶ M.obj} {z' : j' ≫ q' = 0}

theorem matching (a : (ShortComplex.mk j q z).ShortExact)
    (g : V ≅ V') (p : j ≫ g.hom = j') (r : g.hom ≫ q' = q)
    (I : X.IdealSheafData) (u : ℕ → ℕ) (m : ℕ) (T : X.Modules) :
    (sections K j' q' I u m T = ⊥ → sections K j q I u m T = ⊥) ∧
      image K j q I u m T ≤ image K j' q' I u m T := by
  have l : g.inv ≫ q = q' := by rw [← r,Iso.inv_hom_id_assoc]
  have h (s : Γ(symPow V m ⊗ T,⊤)) (hs : s ∈ sections K j q I u m T) :
      (project g.hom m T).app ⊤ s ∈ sections K j' q' I u m T :=
    match_weighted a g p l hs
  constructor
  · intro e
    apply (Submodule.eq_bot_iff _).mpr
    intro s hs
    have b := (Submodule.eq_bot_iff _).mp e _ (h s hs)
    let i := ((sectionsFunctor (⊤ : X.Opens)).mapIso ((symTwist X m T).mapIso g)).toLinearEquiv
    exact i.injective (b.trans i.map_zero.symm)
  rintro y ⟨s,rfl⟩
  refine ⟨⟨_,h s s.property⟩,?_⟩
  change (project g.hom m T ≫ project q' m T).app ⊤ s.val = (project q m T).app ⊤ s.val
  rw [project_comp,r]

theorem same_tests (a : (ShortComplex.mk j q z).ShortExact)
    (a' : (ShortComplex.mk j' q' z').ShortExact)
    (g : V ≅ V') (p : j ≫ g.hom = j') (r : g.hom ≫ q' = q)
    (I : X.IdealSheafData) (u : ℕ → ℕ) (m : ℕ) (T : X.Modules) :
    (sections K j' q' I u m T = ⊥ ↔ sections K j q I u m T = ⊥) ∧
      image K j q I u m T = image K j' q' I u m T := by
  obtain ⟨h,l⟩ := matching K a g p r I u m T
  obtain ⟨k,t⟩ := matching K a' (j':=j) (q':=q) g.symm
    (by rw [← p,Category.assoc,Iso.symm_hom,Iso.hom_inv_id,Category.comp_id])
    (by rw [← r,Iso.symm_hom,Iso.inv_hom_id_assoc]) I u m T
  exact ⟨⟨h,k⟩,le_antisymm l t⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
