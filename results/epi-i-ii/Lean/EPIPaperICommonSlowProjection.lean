import EPIPaperICommonSlowTarget

/-! The map into the vanishing line. If the lower power is zero it is genuinely injective. -/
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
  [V.IsQuasicoherent] {I : X.IdealSheafData} {u₀ : ℕ → ℕ}
attribute [local instance] openAlgebra


variable (K) (j π I u₀ L m)

def quotientAt (z : j ≫ π = 0) :
    sections K j π I u₀ m L.obj →ₗ[K]
    lineJets (K:=K) (j:=j) (π:=π) (I:=I) L m (u₀ m) :=
  (highest K j π I u₀ m L.obj).codRestrict _
    (highest_mem (M:=M) (L:=L) (z:=z) K)

variable {j π I u₀ L m}
theorem quotientAt_injective (a₀ : (ShortComplex.mk j π z).ShortExact)
    (le : Monotone u₀) (zero : sections K j π I u₀ m L.obj = ⊥) :
    Function.Injective (quotientAt (K:=K) (j:=j) (π:=π) (I:=I) (u₀:=u₀) (M:=M) (L:=L) (m:=m+1) z) := by
  intro x y e
  exact highest_injective K a₀ L I le zero (congrArg Subtype.val e)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
