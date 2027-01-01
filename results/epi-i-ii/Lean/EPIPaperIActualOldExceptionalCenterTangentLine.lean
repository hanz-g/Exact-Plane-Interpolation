import EPIPaperICartierSeam
import EPIPaperIActualOriginalFirstConductorSquareLine
import EPIActualNativeCartierLinePullbackInclusion

/-! The actual center ideal restricted in the opposite direction, to
the original old first exceptional P¹. Retain the literal homogeneous
quadratic initial form in its native ideal inclusion, not just its degree.
This is distinct from the exceptional point ideal restricted to Gamma. -/
namespace EPI.Incidence.Coble.MarkLine
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization TopologicalSpace
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
open EPI.Incidence.Coble.Saturation EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.FirstNormalNativeConductor
open EPI.ProjNegativeHomogeneousMultiplication
open EPI.PolynomialJet EPI.Leading
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] Field.toCommRing
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}

def actualOriginalOldExceptionalTangentForm (V : Cover T s) : MvPolynomial (Fin 2) K :=
  top 2 (shift (site (point e) 0) (affine V.equation))

theorem actual_original_old_exceptional_tangent_hom (V : Cover T s) :
    (actualOriginalOldExceptionalTangentForm V).IsHomogeneous 2 :=
  homogeneousComponent_isHomogeneous _ _

variable [CharZero K] [IsAlgClosed K]

theorem actual_original_old_exceptional_center_tangent_inclusion
    (a : FiberEquation.Complete V W) (d : Separated (specialList e)) :
    let j := directionMap d (chooseAll d) 0
    let F := actualOriginalOldExceptionalTangentForm V
    ∃ b : Proj.twistingSheaf (graded K 1) (-2) ≅
        (Scheme.Modules.pullback j).obj (FiberEquation.center V).sheaf,
      b.hom ≫ (Scheme.Modules.pullback j).map (FiberEquation.center V).sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso j).hom =
          negativeHomogeneousMultiplication (graded K 1) (D := 2) F
            ((mem_homogeneousSubmodule _ _).mpr (actual_original_old_exceptional_tangent_hom V)) := by
  let j := directionMap d (chooseAll d) 0
  let F := actualOriginalOldExceptionalTangentForm V
  let hF := actual_original_old_exceptional_tangent_hom V
  let I := FiberEquation.center V
  let C := Hypersurface.ideal hF
  have r : ExactOrder (site (point e) 0) (affine V.equation) 2 :=
    (affine_sextic e V.sextic).1.order 0
  have hEq : I.comap j = C :=
    initial_form (w := site (point e)) d (chooseAll d) 0 (FiberEquation.read V.sextic.degree) r
  have hC : C.IsEffectiveCartier := hEq ▸ SpecialUnion.two V d 0
  have hNZ : F ≠ 0 := r.initial
  obtain ⟨e₀,he₀⟩ := actual_original_first_binary_homogeneous_ideal_is_negative_twist K hF hNZ
  obtain ⟨b,hb⟩ := EPI.ActualNativeCartierLinePullbackInclusion.actual_native_cartier_line_pullback_with_inclusion
    j I C hEq a.central.sextic hC e₀
  exact ⟨b,hb.trans he₀⟩

/-- The same quadratic is the actual exceptional base coefficient of
the selected slow first radial chart, not just a polynomial with the
same pair of zeroes. -/
theorem actual_original_old_exceptional_center_tangent_eval
    (V : Cover T s) (i : Fin 2) (z : Fin 2 → K) (hz : z 0 = 0) :
    eval z (SlowContacts.central (V.slow.first i)) =
      eval (PlaneBlowup.ray i (z 1)) (actualOriginalOldExceptionalTangentForm V) := by
  have r := (affine_sextic e V.sextic).1.order 0
  rw [SlowContacts.central,(V.slow.first_eq i).base]
  change eval z (specialBase (T.first i)) = _
  rw [V.centers.first_base i,actualOriginalOldExceptionalTangentForm,first_site]
  rw [first_site] at r
  exact exceptional_value i r.1 hz

end
end EPI.Incidence.Coble.MarkLine
