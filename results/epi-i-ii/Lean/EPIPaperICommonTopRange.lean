import EPIPaperICommonTopLine

/-! Identify the ideal twist and the space defined by the top coefficient conditions on every chart. -/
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

open Hartogs

variable {r : ℕ}

theorem top_ideal (s : Γ((symPow M.obj m ⊗ L.obj) ⊗ (I^r).sheaf,⊤)) :
    (includeIdeal (symPow M.obj m ⊗ L.obj) (I^r)).app ⊤ s ∈
      lineJets (K:=K) (j:=j) (π:=π) (I:=I) L m r := by
  intro B
  let F := symPow M.obj m ⊗ L.obj
  let f := topCoord B.good.projects.choose B.affine B.twist m
  have : F.IsQuasicoherent := inferInstanceAs (topLine M L m).obj.IsQuasicoherent
  change f (F.presheaf.map B.domain.leTop.op ((includeIdeal F (I^r)).app ⊤ s)) ∈ _
  rw [← Hom.naturality_apply]
  have h := ideal_read (T:=F) (I^r) B.affine f
    ((F ⊗ (I^r).sheaf).presheaf.map B.domain.leTop.op s)
  rw [Scheme.IdealSheafData.ideal_pow] at h
  exact h

theorem top_lift (a₀ : (ShortComplex.mk j π z).ShortExact)
    (x : lineJets (K:=K) (j:=j) (π:=π) (I:=I) L m r) :
    ∃! s : Γ((symPow M.obj m ⊗ L.obj) ⊗ (I^r).sheaf,⊤),
      (includeIdeal (symPow M.obj m ⊗ L.obj) (I^r)).app ⊤ s = x.val :=
  lift_ideal (I^r) (vector (topLine M L m)) x.val (line_cut a₀ x.property)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
