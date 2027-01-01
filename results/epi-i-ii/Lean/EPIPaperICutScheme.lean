import EPIPaperICutSupport
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic

/-! A split cut is isomorphic as a scheme over the ground field to the coproduct of its labelled points. -/
namespace EPI.Incidence.Coble.OldNodes
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing

variable {X Y : Scheme.{u}} {α : Type} [Fintype α]
variable {b : X ⟶ SpecOf K} {J : X.IdealSheafData}

variable {p : α → (SpecOf K ⟶ X)}

abbrev CopiesOf (K : Type u) [Field K] (α : Type) := ∐ (fun _ : α => SpecOf K)
abbrev inj (K : Type u) [Field K] (i : α) := Sigma.ι (fun _ : α => SpecOf K) i
abbrev assemble (p : α → (SpecOf K ⟶ X)) : CopiesOf K α ⟶ X :=
  Sigma.desc (f:=fun _ : α => SpecOf K) p

theorem Cut.closed_assembly (c : Cut b J p) : IsClosedImmersion (assemble p) := by
  have := c.closed
  exact isClosedImmersion_sigmaDesc (X:=fun _ : α => SpecOf K) p
    (fun _ _ h => c.ranges h) (locallyFinite_of_finite _)

theorem Cut.kernel (c : Cut b J p) : (assemble p).ker = J := by
  have := c.closed_assembly
  rw [← (assemble p).iInf_ker_openCover_map_comp (sigmaOpenCover (fun _ : α => SpecOf K)),c.inf]
  apply iInf_congr
  intro i
  change (inj K i ≫ assemble p).ker = _
  exact congrArg Scheme.Hom.ker (show inj K i ≫ assemble p = p i from Sigma.ι_comp_desc _ _)

def Cut.scheme (c : Cut b J p) : CopiesOf K α ≅ J.subscheme := by
  have := c.closed_assembly
  have w := J.ker_subschemeι.trans c.kernel.symm
  have := IsClosedImmersion.isIso_lift J.subschemeι (assemble p) w
  exact asIso (IsClosedImmersion.lift J.subschemeι (assemble p) w.le)

theorem Cut.assembly (c : Cut b J p) : c.scheme.hom ≫ J.subschemeι = assemble p :=
  IsClosedImmersion.lift_fac _ _ _

theorem Cut.section (c : Cut b J p) (i : α) :
    inj K i ≫ c.scheme.hom ≫ J.subschemeι = p i := by
  rw [c.assembly,inj,assemble,Sigma.ι_comp_desc]

theorem Cut.over (c : Cut b J p) :
    c.scheme.hom ≫ J.subschemeι ≫ b = assemble (fun _ : α => 𝟙 (SpecOf K)) := by
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc c.scheme.hom,← Category.assoc,c.section,c.ground,assemble,Sigma.ι_comp_desc]

end
end EPI.Incidence.Coble.OldNodes
