import EPIPaperICommonSymmetricDirectionPullback

/-! I §6.1. Either actual local filtration determines precisely the subbundle on the full length-three mark -/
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

open Branch
variable {I : X.IdealSheafData}

open EPI.Incidence.Coble.SmoothingWithArcs EPI.Mixed
attribute [local instance] openAlgebra


omit [V.IsQuasicoherent] in
theorem exact_three_P (K : Type u) [Field K] [CharZero K] [X.Over (Spec (.of K))]
    (t : Adapted j q e b) (t' : Adapted j' q' e' c)
    (r : j' ≫ q' = 0) (h : IsAffineOpen U)
    (v : (I.support : Set X) ⊆ U) {x : Γ(X,U)} (reg : IsLeftRegular x)
    (ideal : I.ideal ⟨U,h⟩ = Ideal.span {x})
    {D₀ : EPI.Incidence.Coble.Div} {P : Powers} {s : ℚ} (w : FastData D₀ P s)
    {o : ℕ} (ho : o ≤ 1) :
    carries b c (I.ideal ⟨U,h⟩) (order s.den s.num.toNat P.a.toNat P.b.toNat) (P.a.toNat-o) ↔
      (pullback (I^3).subschemeι).map (j ≫ q') = 0 := by
  rw [ideal,actual_flag_iff K w reg b c ho,← ideal]
  exact ⟨entry_direction t t' r h I (by simpa using v),direction_entry t t' r h I⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
