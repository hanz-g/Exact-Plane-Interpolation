import EPIPaperIScalarReadAtMark

/-! A projective value can be computed using either frame. The transition is invertible on the entire overlap. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
open Module
open EPI.Elliptic.MarkedCubic
variable {E H J : InvertibleSheaf X}
open Branch Lift
variable (p : RationalSection K I) {V : X.Opens}
    (u : (I.support : Set X) ⊆ U) (w : (I.support : Set X) ⊆ V)
variable {n : Mark K} {v : Fin 3 → Γ(H.obj,⊤)}

theorem MarkValues.scale {a z x y : K} (ha : a ≠ 0)
    (h : MarkValues n z x y) : MarkValues n (a*z) (a*x) (a*y) := by
  cases n with
  | none =>
    obtain ⟨rfl,rfl,w⟩ := h
    exact ⟨mul_zero _,mul_zero _,mul_ne_zero ha w⟩
  | some n =>
    obtain ⟨u,rfl,rfl⟩ := h
    exact ⟨mul_ne_zero ha u,mul_left_comm _ _ _,mul_left_comm _ _ _⟩

def ReadsMark (p : RationalSection K I) (u : (I.support : Set X) ⊆ U)
    (f : LineFrame H.obj U) (v : Fin 3 → Γ(H.obj,⊤)) (n : Mark K) : Prop :=
  MarkValues n (p.residue u (f.read (v 0))) (p.residue u (f.read (v 1)))
    (p.residue u (f.read (v 2)))

variable {p u}
theorem ReadsMark.change {f : LineFrame H.obj U} (h : ReadsMark p u f v n)
    (g : LineFrame H.obj V) : ReadsMark p w g v n := by
  obtain ⟨a,ha,e⟩ := mark_unit p u w f g
  unfold ReadsMark
  rw [e,e,e]
  exact MarkValues.scale ha h

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
