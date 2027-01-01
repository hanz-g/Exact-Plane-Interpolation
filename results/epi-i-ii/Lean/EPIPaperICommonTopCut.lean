import EPIPaperICommonTopExpand

/-! The chart conditions force scheme-theoretic vanishing on the entire thickened point. -/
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

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {π : V ⟶ M.obj} {z : j ≫ π = 0}

variable {K S : Type u} [Field K] [Field S] [Algebra K S] [X.Over (Spec (.of K))]
  {I : X.IdealSheafData} {u₀ : ℕ → ℕ}
attribute [local instance] openAlgebra


theorem scalar_zero (I : X.IdealSheafData) (h : IsAffineOpen U) (r : ℕ)
    {x : Γ(X,U)} (u : x ∈ I.ideal ⟨U,h⟩ ^ r) :
    ((I ^ r).subschemeι.app U).hom x = 0 := by
  have e := (I ^ r).subschemeι.ker_apply ⟨U,h⟩
  rw [Scheme.IdealSheafData.ker_subschemeι,Scheme.IdealSheafData.ideal_pow] at e
  exact (show x ∈ RingHom.ker ((I ^ r).subschemeι.app U).hom from e ▸ u)

theorem along_basis {β : Type*} (A : β → X.Opens) (p : Opens.IsBasis (Set.range A))
    (T : X.Modules) (s : Γ(T,⊤)) {Y : Scheme.{u}} (g : Y ⟶ X)
    (h : ∀ b, g.pullbackSections T (A b) (T.presheaf.map (A b).leTop.op s) = 0) :
    g.pullbackSections T ⊤ s = 0 := by
  let N := (pushforward g).obj ((pullback g).obj T)
  let f : T ⟶ N := (pullbackPushforwardAdjunction g).unit.app T
  change f.app ⊤ s = 0
  apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
  intro x hx
  obtain ⟨_,⟨b,rfl⟩,q,u⟩ := Opens.isBasis_iff_nbhd.mp p hx
  refine ⟨A b,u,q,?_⟩
  rw [← Hom.naturality_apply,map_zero]
  exact h b

theorem line_cut {r : ℕ} (a₀ : (ShortComplex.mk j π z).ShortExact)
    {s : Γ(symPow M.obj m ⊗ L.obj,⊤)}
    (p : s ∈ lineJets (K:=K) (j:=j) (π:=π) (I:=I) L m r) :
    (I ^ r).subschemeι.pullbackSections (symPow M.obj m ⊗ L.obj) ⊤ s = 0 := by
  apply along_basis _ (cover (M:=M) a₀ L)
  intro B
  obtain ⟨y,e⟩ := top_expand B.good.projects.choose B.affine B.twist
    ((symPow M.obj m ⊗ L.obj).presheaf.map B.domain.leTop.op s)
  rw [e,map_smulₛₗ]
  erw [scalar_zero I B.affine r (p B),zero_smul]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
