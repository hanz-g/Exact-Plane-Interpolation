import EPIPaperICommonSymmetricTransport

/-! Compatibility of the full weighted space and top coefficient with isomorphisms of extension rows. -/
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

variable {V' : X.Modules} {j : D ⟶ V} {q : V ⟶ W} {z : j ≫ q = 0}
  {j' : D ⟶ V'} {q' : V' ⟶ W} {b : Pair V U} {b' : Pair V' U}

def symTwist (X : Scheme.{u}) (m : ℕ) (T : X.Modules) : X.Modules ⥤ X.Modules :=
  (show X.Modules ⥤ X.Modules from SheafOfModules.symmetricPower X.sheaf m) ⋙ tensorRight T

theorem project_comp (f : V ⟶ V') (g : V' ⟶ W) (m : ℕ) (T : X.Modules) :
    project f m T ≫ project g m T = project (f ≫ g) m T := by
  exact ((symTwist X m T).map_comp f g).symm

theorem project_id (V : X.Modules) (m : ℕ) (T : X.Modules) :
    project (𝟙 V) m T = 𝟙 _ := by
  exact (symTwist X m T).map_id V

variable [V.IsQuasicoherent] [V'.IsQuasicoherent]

theorem match_coords (g : V ⟶ V') (p : ∀ i, g.app U (b i) = b' i)
    (h : IsAffineOpen U) (l : LineFrame T U) (s : Γ(symPow V m ⊗ T,⊤)) :
    coords h b' l ((project g m T).app ⊤ s) = coords h b l s := by
  apply (LinearEquiv.symm_apply_eq (localForm h b' l m)).mpr
  rw [project_at h b l s,match_write g p]
  rfl

theorem match_weighted [D.IsQuasicoherent] [W.IsQuasicoherent]
    (a : (ShortComplex.mk j q z).ShortExact)
    (g : V ≅ V') (p : j ≫ g.hom = j') (r : g.inv ≫ q = q')
    {I : X.IdealSheafData} {u : ℕ → ℕ} {s : Γ(symPow V m ⊗ T,⊤)}
    (v : s ∈ weighted j q I u m T) :
    (project g.hom m T).app ⊤ s ∈ weighted j' q' I u m T := by
  intro U h e b' t l
  obtain ⟨b,x,k⟩ := match_pair a g p r h t
  rw [match_coords g.hom k h l s]
  exact v U h e b x l

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
