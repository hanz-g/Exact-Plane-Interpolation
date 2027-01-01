import EPIPaperIEulerTwoLines
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import EPIPaperICommonLatticeDegree

/-! Paper I, Section 2, equation (2.1). On a fixed parametrization, identify the normal line and
the pullback of every signed marked class. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass projectiveLine)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk eulerDegree_mk pullback_mk)
open EPI.Incidence.Coble.CurveEuler (standard Sym toBinary standard_ground)
open EPI.Incidence.Coble.ProjCoordinates (graded ground)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {K : Type u} [Field K]

section
/-! The basis comparison of the two projective lines carries every integral twist. -/
def standardTwist (K : Type u) [Field K] (n : ℤ) :
    (Scheme.Modules.pullback (standard K).hom).obj (Proj.twistingSheaf (CurveEuler.Sym K) n) ≅
      Proj.twistingSheaf (graded K 1) n := by
  let y := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 2))
  have h : Function.Surjective (toBinary K) := y.surjective
  exact Proj.pullbackTwistingSheafIso (toBinary K)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective (toBinary K) h)
    (SymmetricAlgebra.ι K (Fin 2 → K))
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin 2 → K))
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K (Fin 2 → K) id (by simp)) n
end

section
/-! An arbitrary marked class on the fixed parametrization. -/
variable {Z : Scheme.{u}} [Z.Over (Spec (.of K))]

/-- Read the degree on a curve with a fixed parametrization, while
keeping the binary coordinates of the pencil unchanged. -/
theorem from_degree (e : Proj (graded K 1) ≅ Z)
    (hg : e.hom ≫ (Z ↘ Spec (.of K)) = ground K 1)
    (M : InvertibleSheaf Z) (n : ℤ) (h : M.eulerDegree K = n) :
    Nonempty (Proj.twistingSheaf (graded K 1) n ≅ (Scheme.Modules.pullback e.hom).obj M.obj) := by
  let q := standard K
  let a := q.symm ≪≫ e
  have ha : a.hom ≫ (Z ↘ Spec (.of K)) = projectiveLine K ↘ Spec (.of K) := by
    change (q.inv ≫ e.hom) ≫ _ = _
    rw [Category.assoc,hg,← standard_ground]
    exact q.inv_hom_id_assoc _
  let T := (InvertibleSheaf.pullback a.hom).obj M
  have d : T.eulerDegree K = n := by
    rw [← eulerDegree_mk]
    exact (LineBundleClass.eulerDegree_pullback_of_isIso (k:=K) a.hom ha (mk M)).trans
      ((eulerDegree_mk K M).trans h)
  obtain ⟨i⟩ := (projectiveLine.nonempty_iso_twistingSheaf_iff K T n).mpr d
  have k : q.hom ≫ a.hom = e.hom := q.hom_inv_id_assoc e.hom
  exact ⟨(standardTwist K n).symm ≪≫ (Scheme.Modules.pullback q.hom).mapIso i.symm ≪≫
    (Scheme.Modules.pullbackComp q.hom a.hom).app M.obj ≪≫
    (Scheme.Modules.pullbackCongr k).app M.obj⟩
end

section
/-! Both the restriction of each signed divisor and the normal line on the same parametrization. -/
open EPI.Incidence.Marked hiding X
open EPI.ActualNormalConnecting
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter Hartogs
open TwoWeights
attribute [local instance] Hartogs.over overClosed
variable {v : Ten → K × K} (d : Function.Injective v) (C : Realized K (strict v J))
  (e : Proj (graded K 1) ≅ C.ideal.subscheme)
  (hg : e.hom ≫ (C.ideal.subscheme ↘ Spec (.of K)) = ground K 1)
include d hg

theorem signed_on_sextic (D : Div) :
    Nonempty (Proj.twistingSheaf (graded K 1) (-2 * Kdot D) ≅
      (Scheme.Modules.pullback e.hom).obj (BinaryFrame.onCurve C (Lattice.whole d D)).obj) := by
  have : IsIntegral C.ideal.subscheme := IsIntegral.of_isIso ((standard K).symm ≪≫ e).hom
  refine from_degree e hg _ _ ?_
  rw [Lattice.degree_whole d C (by simp [Nonnegative,J]),marked_J,scale_pair]
  rfl

theorem normal_minus_four :
    Nonempty (Proj.twistingSheaf (graded K 1) (-4) ≅
      (Scheme.Modules.pullback e.hom).obj (EPI.ActualNormalConnecting.normal C.ideal)) := by
  have : IsIntegral C.ideal.subscheme := IsIntegral.of_isIso ((standard K).symm ≪≫ e).hom
  have hn : Nonnegative J := by simp [Nonnegative,J]
  have hd := Lattice.degree_marked d C hn hn
  obtain ⟨u⟩ := from_degree e hg (BinaryFrame.onCurve C (markedLine (separate d) J)) (-4)
    (hd.trans (by simp [pair,J]))
  exact ⟨u ≪≫ (Scheme.Modules.pullback e.hom).mapIso C.iso⟩
end

end
end EPI.Incidence.Coble.NormalPencil
