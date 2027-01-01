import EPIPaperIScalarPoleTransport
import EPIPaperIScalarTraceResidue

/-! Two frames on unrelated opens evaluate on the same rational mark with a single multiplier for all sections. -/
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

theorem residue_restrict (i : V ⟶ U) (y : Γ(X,U)) :
    p.residue w (X.presheaf.map i.op y) = p.residue u y :=
  congrArg (fun z => (Scheme.ΓSpecIso (.of K)).hom z)
    (cut_before p.x (p.full w) i (p.full u) y)

theorem LineFrame.transition.invertible {f : LineFrame T U} {g : LineFrame T V}
    {j : V ⟶ U} {a : Γ(X,V)} (l : f.transition g j a) : IsUnit a := by
  obtain ⟨d,b⟩ := (f.restrict j).at_self.2 g.section₀
  apply isUnit_of_dvd_one
  refine ⟨d,?_⟩
  apply (f.restrict j).at_self.1
  change (1 : Γ(X,V)) • (f.restrict j).section₀ = (a*d) • (f.restrict j).section₀
  rw [one_smul,mul_smul,show d • (f.restrict j).section₀ = g.section₀ from b]
  exact l

theorem mark_unit (f : LineFrame H.obj U) (g : LineFrame H.obj V) :
    ∃ a : K, a ≠ 0 ∧ ∀ s, p.residue w (g.read s) = a * p.residue u (f.read s) := by
  let i : U ⊓ V ⟶ U := homOfLE inf_le_left
  let j : U ⊓ V ⟶ V := homOfLE inf_le_right
  have t : (I.support : Set X) ⊆ (U ⊓ V : X.Opens) := fun _ h => ⟨u h,w h⟩
  obtain ⟨d,l⟩ := transitions f (g.restrict j) i
  refine ⟨p.residue t d,(l.invertible.map (p.residue t)).ne_zero,fun s => ?_⟩
  rw [← residue_restrict p w t j,← LineFrame.restrict_value,l.read,
    map_mul,residue_restrict p u t i]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
