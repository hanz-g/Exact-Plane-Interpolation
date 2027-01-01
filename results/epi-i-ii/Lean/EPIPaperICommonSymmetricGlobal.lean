import EPIPaperICommonSymmetricSupport

/-! The weighted space in §3 is a submodule of ordinary sections of the twisted symmetric power. -/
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

variable {j : D ⟶ V} {q : V ⟶ W}
variable {b : Pair V U} {b' : Pair V O}

variable [V.IsQuasicoherent]

theorem coords_smul (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame T U)
    (s : Γ(symPow V m ⊗ T,⊤)) (r : Γ(X,⊤)) :
    coords h b l (r • s) = X.presheaf.map U.leTop.op r • coords h b l s := by
  unfold coords
  rw [Scheme.Modules.map_smul,_root_.map_smul]

def weighted (j : D ⟶ V) (q : V ⟶ W) (I : X.IdealSheafData) (u : ℕ → ℕ)
    (m : ℕ) (T : X.Modules) : Submodule Γ(X,⊤) Γ(symPow V m ⊗ T,⊤) where
  carrier := {s | Allowed j q I u s}
  zero_mem' := by
    intro U h e b _ l
    simp [coords]
  add_mem' := by
    intro s t hs ht U h e b a l
    have x := Submodule.add_mem _ (hs U h e b a l) (ht U h e b a l)
    simpa only [coords,map_add] using x
  smul_mem' := by
    intro r s hs U h e b a l
    rw [coords_smul]
    exact Submodule.smul_mem _ _ (hs U h e b a l)

theorem mem_weighted {I : X.IdealSheafData} {u : ℕ → ℕ} {s : Γ(symPow V m ⊗ T,⊤)} :
    s ∈ weighted j q I u m T ↔ Allowed j q I u s := Iff.rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
