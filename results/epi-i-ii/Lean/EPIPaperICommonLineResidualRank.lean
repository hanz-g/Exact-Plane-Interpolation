import EPIPaperICommonLineReadLinear

/-! Removing the prescribed factor cannot increase the dimension of the top quotient. -/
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

attribute [local instance] openAlgebra


theorem residual_rank [IsIntegral X] (w : LineFrame M.obj U) (h : IsAffineOpen U)
    (l : LineFrame L.obj U) (e : LineFrame E.obj U) {b : Γ(X,U)} (n : b ≠ 0)
    (B : Submodule K Γ(symPow M.obj m ⊗ L.obj,⊤)) [Module.Finite K B] :
    Module.Finite K (residual K w h l e b B) ∧
      Module.finrank K (residual K w h l e b B) ≤ Module.finrank K B := by
  let P := residual K w h l e b B
  let r := (readScaled K e b).domRestrict P
  have i : Function.Injective r := (scaled_injective K (E:=E) e n).comp P.subtype_injective
  have j : LinearMap.range r ≤ B.map (readTop K w h l m) := by
    rintro _ ⟨t,rfl⟩
    exact t.property
  have := Submodule.finiteDimensional_of_le j
  exact ⟨Module.Finite.equiv (LinearEquiv.ofInjective r i).symm,
    (LinearMap.finrank_range_of_inj i).symm.le.trans
      ((Submodule.finrank_mono j).trans (Submodule.finrank_map_le _ B))⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
