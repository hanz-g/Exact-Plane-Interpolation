import EPIPaperICommonLiftOnRadius
import EPIActualNativePulledIdealGeneratorFrameBasis

/-! Tensor the two given frames on all subopens. Inclusion of an ideal twist is multiplication by its local equation. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualIdealRegularFrame EPI.ActualOpenModuleFrame
open EPI.ActualNativePulledIdealGeneratorFrameBasis
open Hartogs BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N : X.Modules} {I : X.IdealSheafData} {U V : X.Opens}


def together (b : LineFrame M U) (n : LineFrame N U) : LineFrame (M ⊗ N) U where
  section₀ := tmulRight M (L:=N) (U:=U) n.section₀ b.section₀
  frame V i := by
    rw [map_tmulRight]
    have q := (bijective_tmulRight M (L:=N) (U:=V) (n.restrict i).section₀ (n.restrict i).frame).comp
      (b.frame V i)
    convert q using 1
    funext r
    exact (map_smul (tmulRight M (L:=N) (U:=V) (n.restrict i).section₀) r
      (M.presheaf.map i.op b.section₀)).symm

theorem included (b : LineFrame M U) (n : LineFrame I.sheaf U) :
    (includeIdeal M I).app U (together b n).section₀ =
      (show Γ(X,U) from I.sheafι.app U n.section₀) • b.section₀ := by
  exact (congrArg ((ρ_ M).hom.app U)
      (whiskerLeft_app_tmulRight M I.sheafι (U:=U) n.section₀ b.section₀)).trans
    (rightUnitor_hom_app_tmulRight M (U:=U) _ _)

end
end EPI.Incidence.Coble.TwoWeights.Lift
