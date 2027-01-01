import EPIPaperICommonSymmetricDirectionProfile
import EPIPaperICommonSymmetricSaturatedPencil

/-! A congruence of lines along the thick mark determines equality of both global weighted spaces -/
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
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {D M L : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

variable {D' M' : InvertibleSheaf X} {j' : D'.obj ⟶ V} {q' : V ⟶ M'.obj}
  {z' : j' ≫ q' = 0} {e : LineFrame D.obj U} {e' : LineFrame D'.obj U}
  {b c : Pair V U} {d : ℕ}


theorem same_flag (h : IsAffineOpen U) (l : LineFrame T U)
    (J : Ideal Γ(X,U)) {u₀ : ℕ → ℕ}
    (a : Monotone u₀) (s : ∀ i, u₀ (i+1) ≤ u₀ i + d)
    (r : c.repr (b false) true ∈ J^d) (x : Γ(symPow V m ⊗ T,⊤)) :
    coords h b l x ∈ flag J u₀ m ↔ coords h c l x ∈ flag J u₀ m := by
  apply direction_iff a s b c r
  exact (frame V h l m).injective ((reconstruct h b l x).trans (reconstruct h c l x).symm)

theorem same_weighted (a : (ShortComplex.mk j q z).ShortExact)
    (a' : (ShortComplex.mk j' q' z').ShortExact) (h : IsAffineOpen U)
    (t : Adapted j q e b) (t' : Adapted j' q' e' c) (l : LineFrame T U)
    (I : X.IdealSheafData) (p : (I.support : Set X) ⊆ U)
    {u₀ : ℕ → ℕ} (g : Monotone u₀) (s : ∀ i, u₀ (i+1) ≤ u₀ i + d)
    (r : c.repr (b false) true ∈ (I.ideal ⟨U,h⟩)^d) (m : ℕ) :
    weighted j q I u₀ m T = weighted j' q' I u₀ m T := by
  ext x
  rw [mem_weighted,mem_weighted,one_chart a h t l I p g,one_chart a' h t' l I p g]
  exact same_flag h l _ g s r x

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
