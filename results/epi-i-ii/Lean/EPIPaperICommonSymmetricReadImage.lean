import EPIPaperICommonSymmetricGeometric

/-! Read the top image inside sections of the residual line on the curve by restoring the crossing factor on the reference chart. -/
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

def LineFrame.synthesis (e : LineFrame T U) : Γ(X,U) ≃ₗ[Γ(X,U)] Γ(T,U) :=
  LinearEquiv.ofBijective ((LinearMap.id (R:=Γ(X,U))).smulRight e.section₀) e.at_self

def LineFrame.read (e : LineFrame T U) (s : Γ(T,⊤)) : Γ(X,U) :=
  e.synthesis.symm (T.presheaf.map U.leTop.op s)

theorem LineFrame.read_smul (e : LineFrame T U) (s : Γ(T,⊤)) (r : Γ(X,⊤)) :
    e.read (r • s) = X.presheaf.map U.leTop.op r * e.read s := by
  unfold read
  rw [Scheme.Modules.map_smul,_root_.map_smul,smul_eq_mul]

theorem LineFrame.read_eq (e : LineFrame T U) (s : Γ(T,⊤)) (r : Γ(X,U)) :
    e.read s = r ↔ T.presheaf.map U.leTop.op s = r • e.section₀ :=
  LinearEquiv.symm_apply_eq _

def readImage (C : Chart j q L.obj) (I : X.IdealSheafData) (u : ℕ → ℕ)
    (m : ℕ) (e : LineFrame T C.domain) (b : Γ(X,C.domain)) : Submodule K Γ(T,⊤) where
  carrier := {s | ∃ t : sections K j q I u m L.obj,
    coords C.affine C.pair C.twist t.val (Fin.last m) = b * e.read s}
  zero_mem' := by
    refine ⟨0,?_⟩
    simp [coords,LineFrame.read]
  add_mem' := by
    rintro s t ⟨x,h⟩ ⟨y,g⟩
    refine ⟨x+y,?_⟩
    change coords _ _ _ (x.val + y.val) _ = _
    simp only [coords,LineFrame.read] at h g
    simp only [coords,LineFrame.read,map_add,Pi.add_apply,h,g,mul_add]
  smul_mem' := by
    rintro r s ⟨x,h⟩
    refine ⟨r • x,?_⟩
    change coords _ _ _ (baseRingToGlobalSections K X r • x.val) _ =
      b * e.read (baseRingToGlobalSections K X r • s)
    rw [coords_smul,Pi.smul_apply,smul_eq_mul,h,LineFrame.read_smul,mul_left_comm]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
