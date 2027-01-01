import EPIPaperIScalarTraitFrame

/-! The same multiplier works for both centred sections at a marked point. -/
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

def ReadsPair (p : RationalSection K I) (s t : Γ(H.obj,⊤)) (a b : K) : Prop :=
  ∃ (U : X.Opens) (u : (I.support : Set X) ⊆ U) (f : LineFrame H.obj U) (r : K),
    r ≠ 0 ∧ p.residue u (f.read s) = r*a ∧ p.residue u (f.read t) = r*b

variable {p}
theorem ReadsPair.every_frame {s t : Γ(H.obj,⊤)} {a b : K} (g : ReadsPair p s t a b)
    (f : LineFrame H.obj U) :
    ∃ r : K, r ≠ 0 ∧ p.residue u (f.read s) = r*a ∧ p.residue u (f.read t) = r*b := by
  obtain ⟨V,w,e,r,hr,h,k⟩ := g
  obtain ⟨d,hd,v⟩ := mark_unit p w u e f
  exact ⟨d*r,mul_ne_zero hd hr,by rw [v,h,mul_assoc],by rw [v,k,mul_assoc]⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
