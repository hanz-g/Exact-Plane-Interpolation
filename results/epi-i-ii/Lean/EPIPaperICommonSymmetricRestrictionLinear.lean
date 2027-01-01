import EPIPaperICommonSymmetricSubspace
import EPIActualSurfaceScalars

/-! Take the actual K-linear pullback on global sections, and impose a subspace by inverse image. -/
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

open EPI.ActualNormalConnecting
variable {K : Type u} [Field K] [X.Over (Spec (CommRingCat.of K))]
variable {N : X.Modules} (C : Realized K N)
attribute [local instance] overClosed

def along (T : X.Modules) : Γ(T,⊤) →ₗ[K] Γ((Scheme.Modules.pullback C.ideal.subschemeι).obj T,⊤) where
  toFun := Hartogs.pullTop C.ideal.subschemeι T
  map_add' := map_add (C.ideal.subschemeι.pullbackSections T ⊤)
  map_smul' := by
    have : C.ideal.subschemeι.IsOver (Spec (CommRingCat.of K)) := ⟨rfl⟩
    intro r s
    change Hartogs.pullTop _ _ (baseRingToGlobalSections K X r • s) =
      baseRingToGlobalSections K C.ideal.subscheme r • _
    rw [Hartogs.pullTop_smul,Scheme.Hom.appTop_baseRingToGlobalSections]

def obey (T : X.Modules) (B : Submodule K Γ((Scheme.Modules.pullback C.ideal.subschemeι).obj T,⊤)) :
    Submodule K Γ(T,⊤) := B.comap (along C T)

theorem mem_obey (T : X.Modules) (B : Submodule K Γ((Scheme.Modules.pullback C.ideal.subschemeι).obj T,⊤))
    (t : Γ(T,⊤)) : t ∈ obey C T B ↔ C.ideal.subschemeι.pullbackSections T ⊤ t ∈ B :=
  Iff.rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
