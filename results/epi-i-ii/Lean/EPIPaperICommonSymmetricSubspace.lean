import EPIPaperICommonSymmetricLast

/-! Describe the constraint in H using the actual subspace B of the quotient bundle. Both descriptions restore the same power of the other equation. -/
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
variable {C A : Chart j q L.obj} {I : X.IdealSheafData} {u : ℕ → ℕ}

include z in
theorem readImage_iff (C : Chart j q L.obj) (w : LineFrame M.obj C.domain)
    (k : q.app C.domain (C.pair true) = w.section₀) (e : LineFrame T C.domain)
    (b : Γ(X,C.domain)) (s : Γ(T,⊤)) :
    s ∈ readImage K C I u m e b ↔
      ∃ t ∈ image K j q I u m L.obj, topRead C.affine w C.twist t = b * e.read s := by
  constructor
  · rintro ⟨t,r⟩
    exact ⟨_,⟨t,rfl⟩,(read_project (z:=z) C w k t.val).trans r⟩
  rintro ⟨_,⟨t,rfl⟩,r⟩
  exact ⟨t,(read_project (z:=z) C w k t.val).symm.trans r⟩

def residual (w : LineFrame M.obj U) (h : IsAffineOpen U) (l : LineFrame L.obj U)
    (e : LineFrame T U) (b : Γ(X,U))
    (B : Submodule K Γ(symPow M.obj m ⊗ L.obj,⊤)) : Submodule K Γ(T,⊤) where
  carrier := {s | ∃ t ∈ B, topRead h w l t = b * e.read s}
  zero_mem' := ⟨0,B.zero_mem,by simp only [topRead,LineFrame.read,map_zero,Submodule.coe_zero,mul_zero]⟩
  add_mem' := by
    rintro s t ⟨x,hx,p⟩ ⟨y,hy,q⟩
    refine ⟨x+y,B.add_mem hx hy,?_⟩
    simp only [topRead,LineFrame.read] at p q
    simp only [topRead,LineFrame.read,map_add,Submodule.coe_add,p,q,mul_add]
  smul_mem' := by
    rintro r s ⟨t,ht,k⟩
    refine ⟨r • t,B.smul_mem r ht,?_⟩
    change topRead h w l (baseRingToGlobalSections K X r • t) =
      b * e.read (baseRingToGlobalSections K X r • s)
    unfold topRead at *
    rw [Scheme.Modules.map_smul,_root_.map_smul,Submodule.coe_smul,_root_.map_smul,
      smul_eq_mul,k,LineFrame.read_smul,mul_left_comm]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
