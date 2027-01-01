import EPIPaperICommonNegativeTop
import EPIPaperICommonZeroProjection

/-! Vanishing by descent through the successive top quotient lines. -/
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


theorem empty_of_quotient (m : ℕ) (z : j ≫ π = 0)
    (u : Function.Injective (highest K j π I u₀ m L.obj))
    (p : Subsingleton (lineJets (K:=K) (j:=j) (π:=π) (I:=I) L m (u₀ m))) :
    sections K j π I u₀ m L.obj = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x h
  let y : sections K j π I u₀ m L.obj := ⟨x,h⟩
  have e : quotientAt (K:=K) (j:=j) (π:=π) (I:=I) (u₀:=u₀)
      (M:=M) (L:=L) (m:=m) z y = 0 := Subsingleton.elim _ _
  have t : highest K j π I u₀ m L.obj y = 0 := congrArg Subtype.val e
  exact congrArg Subtype.val (u (t.trans (map_zero _).symm))

theorem empty_flag (a₀ : (ShortComplex.mk j π z).ShortExact)
    (d : Monotone u₀) (p : ∀ a ≤ m, Subsingleton (lineJets (K:=K) (j:=j) (π:=π)
      (I:=I) L a (u₀ a))) : sections K j π I u₀ m L.obj = ⊥ := by
  induction m with
  | zero => exact empty_of_quotient _ z (root_sections (M:=M) j π K I u₀ L.obj) (p 0 le_rfl)
  | succ m h =>
    have v := h fun a w => p a (Nat.le_succ_of_le w)
    exact empty_of_quotient _ z (highest_injective (M:=M) K a₀ L I d v) (p _ le_rfl)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
