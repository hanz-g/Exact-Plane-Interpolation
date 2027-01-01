import EPIPaperICommonLineDetection

/-! Base-field linearity of the two readings on a reference open. -/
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

variable {Z : X.Opens}


variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
variable {M L E : InvertibleSheaf X}


abbrev openAlgebra (U : X.Opens) : Algebra K Γ(X,U) :=
  ((X.presheaf.map U.leTop.op).hom.comp (baseRingToGlobalSections K X)).toAlgebra

attribute [local instance] openAlgebra

def readScaled (e : LineFrame T U) (b : Γ(X,U)) : Γ(T,⊤) →ₗ[K] Γ(X,U) where
  toFun := fun t => b * e.read t
  map_add' := by intros; simp only [LineFrame.read,map_add,mul_add]
  map_smul' := by
    intro r t
    change b * e.read (baseRingToGlobalSections K X r • t) =
      X.presheaf.map U.leTop.op (baseRingToGlobalSections K X r) * (b * e.read t)
    rw [LineFrame.read_smul,mul_left_comm]

def readTop (w : LineFrame M.obj U) (h : IsAffineOpen U) (l : LineFrame L.obj U) (m : ℕ) :
    Γ(symPow M.obj m ⊗ L.obj,⊤) →ₗ[K] Γ(X,U) where
  toFun := topRead h w l
  map_add' := by
    intro s t
    simp only [topRead,map_add,Submodule.coe_add]
  map_smul' := by
    intro r t
    change topRead h w l (baseRingToGlobalSections K X r • t) =
      X.presheaf.map U.leTop.op (baseRingToGlobalSections K X r) * topRead h w l t
    unfold topRead
    rw [Scheme.Modules.map_smul,_root_.map_smul,Submodule.coe_smul,_root_.map_smul,smul_eq_mul]

theorem scaled_injective [IsIntegral X] (e : LineFrame E.obj U) {b : Γ(X,U)} (n : b ≠ 0) :
    Function.Injective (readScaled K e b) := by
  have := nonempty_of_section n
  exact fun _ _ g => e.read_injective (L:=E) this (mul_left_cancel₀ n g)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
