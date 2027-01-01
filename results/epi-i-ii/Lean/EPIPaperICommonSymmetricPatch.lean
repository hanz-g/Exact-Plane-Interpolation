import EPIPaperICommonSymmetricRefinement

/-! Regularity only requires clearing the twist factor on the overlap. The radial multiplier need not be a unit on the larger chart. -/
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

variable {C A : Chart j q T} {P : X.Opens}

structure Transition (C A : Chart j q T) (U : X.Opens) where
  toRef : U ⟶ C.domain
  toLocal : U ⟶ A.domain
  affine : IsAffineOpen U
  live : Nonempty U
  lead : Γ(X,U)
  off : Γ(X,U)
  twist : Γ(X,U)
  vector : shrink V toRef (C.pair true) =
    lead • shrink V toLocal (A.pair true) + off • shrink V toLocal (A.pair false)
  line : (A.twist.restrict toLocal).section₀ = twist • (C.twist.restrict toRef).section₀

theorem on_patch (a : (ShortComplex.mk j q z).ShortExact)
    (g : Transition C A U)
    (v : Fin (m+1) → Γ(X,C.domain)) (w : Fin (m+1) → Γ(X,A.domain))
    (h : shift g.lead g.off (baseMap g.toRef ∘ v) = g.twist • (baseMap g.toLocal ∘ w)) :
    Agree (C.value v) (A.value w) := by
  obtain ⟨b,t,p,r⟩ := refine_pair a (C:=A) g.toLocal g.affine
  have y : shrink V g.toRef (C.pair false) = b false :=
    (first_unit (C:=C) g.toRef).trans t.includes
  have x := g.vector
  rw [p,r] at x
  have d := restrict_coordinates g.toRef C.affine g.affine C.twist
    (C.twist.restrict g.toRef) C.pair b 1 g.lead g.off (one_smul _ _).symm y x v
  rw [one_smul,h] at d
  refine ⟨U,g.live,g.toRef,g.toLocal,d.trans ?_⟩
  rw [restrict_value (C:=A) g.toLocal g.affine p r w]
  exact (twisted_scale g.affine _ _ g.twist g.line b _).symm

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
