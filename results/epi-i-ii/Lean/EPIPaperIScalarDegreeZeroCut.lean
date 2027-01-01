import EPIPaperIScalarDegreeOnePoint

/-! A degree-zero line on an integral proper curve has no nonempty proper zero scheme, even without any marked rational point. -/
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
open TauCeti.AlgebraicGeometry
open EPI.NativeConormalRatio

open Branch
open CurveEuler (HasGenus)
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
variable [RelativeDimensionLE 1 (X ↘ Spec (.of K))]


theorem degree_zero_cut (hd : E.eulerDegree K = 0) (s : Γ(E.obj,⊤)) :
    E.zeroIdealSheaf s = ⊥ ∨ E.zeroIdealSheaf s = ⊤ := by
  by_cases n : s = 0
  · exact Or.inl ((E.zeroIdealSheaf_eq_bot_iff s).mpr n)
  right
  let D := E.zeroIdealSheaf s
  let v := D.subschemeι ≫ X ↘ Spec (.of K)
  obtain ⟨hf,r⟩ := point_cut_rank (E:=E) K n
  have a := (Scheme.Hom.finrank_eq_zero_iff_notMem_range v (default : Spec (.of K))).mp
    (Int.ofNat.inj (r.trans hd))
  exact D.ker_subschemeι.symm.trans ((Scheme.Hom.ker_eq_top_iff_isEmpty D.subschemeι).mpr
    ⟨fun x => a ⟨x,Subsingleton.elim _ _⟩⟩)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
