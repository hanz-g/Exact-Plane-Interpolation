import EPIPaperIScalarOriginalBothMarks
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

/-! Every nonzero section of a degree-one line on the proper integral curve cuts out a rational section, scheme-theoretically. No algebraic closure is required. -/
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


theorem point_cut_rank
    (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [RelativeDimensionLE 1 (X ↘ Spec (.of K))]
    {E : InvertibleSheaf X} {s : Γ(E.obj,⊤)} (n : s ≠ 0) :
    let v := (E.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of K)
    IsFinite v ∧ (v.finrank (default : Spec (.of K)) : ℤ) = E.eulerDegree K := by
  let D := E.zeroIdealSheaf s
  let hD := E.isEffectiveCartier_zeroIdealSheaf n
  let v := D.subschemeι ≫ X ↘ Spec (.of K)
  have : IsFinite v := hD.isFinite_subschemeι_comp
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial X).obj 0
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial X).obj 1
  have r := hD.eulerDegree_inv_mk_toInvertibleSheaf K D (default : Spec (.of K))
  rw [E.mk_toInvertibleSheaf_zeroIdealSheaf n,inv_inv,LineBundleClass.eulerDegree_mk] at r
  exact ⟨inferInstance,r.symm⟩

theorem degree_one_point [RelativeDimensionLE 1 (X ↘ Spec (.of K))]
    (hd : E.eulerDegree K = 1) {s : Γ(E.obj,⊤)} (n : s ≠ 0) :
    ∃ p : RationalSection K (E.zeroIdealSheaf s),
      p.x (IsLocalRing.closedPoint K) ∉ E.obj.nonvanishingLocus s := by
  let D := E.zeroIdealSheaf s
  let v := D.subschemeι ≫ X ↘ Spec (.of K)
  obtain ⟨hf,r⟩ := point_cut_rank (E:=E) K n
  have : IsIso v := (Scheme.Hom.isIso_iff_finrank_eq_one v (default : Spec (.of K))).mpr
    (Int.ofNat.inj (r.trans hd))
  let p : RationalSection K D :=
    ⟨inv v ≫ D.subschemeι, (Category.assoc _ _ _).trans (IsIso.inv_hom_id v),
      ((Scheme.Hom.ker_comp_of_isIso (inv v) D.subschemeι).trans D.ker_subschemeι).symm⟩
  refine ⟨p,fun h => ?_⟩
  apply (E.notMem_support_zeroIdealSheaf_iff s _).mpr h
  have b : (D.support : Set X) = closure (Set.range p.x) :=
    (congrArg (fun J : X.IdealSheafData => (J.support : Set X)) p.cut).trans p.x.support_ker
  change p.x (IsLocalRing.closedPoint K) ∈ (D.support : Set X)
  rw [b]
  exact subset_closure (Set.mem_range_self _)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
