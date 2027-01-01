import EPIPaperIScalarLocalSection
import EPIPaperICommonSymmetricDetection

/-! A restriction-compatible family on any indexed basis of opens glues uniquely, including repeated frames on the same open. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {V W T D : X.Modules} {U O : X.Opens} {m : ℕ}
variable {M L P : InvertibleSheaf X}


open TopologicalSpace

theorem basis_glue {ι : Type*} (B : ι → X.Opens) (h : Opens.IsBasis (Set.range B))
    (T : X.Modules) (s : ∀ i, Γ(T,B i))
    (r : ∀ i j, ∀ f : B i ⟶ B j, T.presheaf.map f.op (s j) = s i) :
    ∃! x : Γ(T,⊤), ∀ i, T.presheaf.map (B i).leTop.op x = s i := by
  let F : TopCat.Sheaf Ab X := ⟨T.presheaf,T.isSheaf⟩
  have c : (⊤ : X.Opens) ≤ ⨆ i, B i := by
    intro x hx
    obtain ⟨_,⟨i,rfl⟩,a,_⟩ := Opens.isBasis_iff_nbhd.mp h hx
    exact Opens.mem_iSup.mpr ⟨i,a⟩
  apply F.existsUnique_gluing' B ⊤ (fun i => (B i).leTop) c s
  intro i j
  apply TopCat.Presheaf.IsSheaf.section_ext T.isSheaf
  intro x hx
  obtain ⟨_,⟨k,rfl⟩,a,l⟩ := Opens.isBasis_iff_nbhd.mp h (show x ∈ B i ⊓ B j from hx)
  refine ⟨B k,l,a,?_⟩
  let p : B k ⟶ B i := homOfLE (l.trans inf_le_left)
  let q : B k ⟶ B j := homOfLE (l.trans inf_le_right)
  exact (nested T _ _ _ p).trans ((r _ _ p).trans
    ((r _ _ q).symm.trans (nested T _ _ _ q).symm))

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
