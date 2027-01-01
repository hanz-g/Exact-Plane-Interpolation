import EPIPaperISeamBranchRoots

/-! Keep the labels when taking a finite reduced intersection on either of the two incident curves. -/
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

structure Cut (b : X ⟶ SpecOf K) (J : X.IdealSheafData) (p : α → (SpecOf K ⟶ X)) : Prop where
  closed : ∀ i, IsClosedImmersion (p i)
  ground : ∀ i, p i ≫ b = 𝟙 _
  separate : _root_.Pairwise (fun i j => (p i).ker ⊔ (p j).ker = ⊤)
  product : J = ∏ i, (p i).ker

theorem Cut.inf (c : Cut b J p) : J = ⨅ i, (p i).ker :=
  c.product.trans (MarkLine.Points.product c.separate)

theorem Cut.points (c : Cut b J p) : MarkLine.Points b J α :=
  ⟨p,fun i => ⟨c.closed i,c.ground i⟩,c.separate,c.inf⟩

theorem Cut.le (c : Cut b J p) (i : α) : J ≤ (p i).ker := c.inf.le.trans (iInf_le _ i)

theorem Cut.image (c : Cut b J p) (f : X ⟶ Y) [IsClosedImmersion f] (g : Y ⟶ SpecOf K)
    (e : f ≫ g = b) : Cut g (J.map f) (fun i => p i ≫ f) := by
  have := c.closed
  have s : _root_.Pairwise (fun i j => (p i ≫ f).ker ⊔ (p j ≫ f).ker = ⊤) := by
    intro i j n
    rw [ModifiedCentre.misses_iff,comap_comp,ProjectiveMarks.pull_kernel]
    exact (ModifiedCentre.misses_iff _ _).mp (c.separate n)
  refine ⟨fun _ => inferInstance,fun i => by rw [Category.assoc,e,c.ground],s,?_⟩
  rw [c.inf,(map_gc f).u_iInf,MarkLine.Points.product (p:=fun i => p i ≫ f) s]
  simp only [map_ker]

theorem Cut.pull {g : Y ⟶ SpecOf K} {I : Y.IdealSheafData} {q : α → (SpecOf K ⟶ Y)}
    (c : Cut g I q) (f : X ⟶ Y) [IsClosedImmersion f] (r : f.ker ≤ I) :
    ∃ p : α → (SpecOf K ⟶ X), (∀ i, p i ≫ f = q i) ∧ Cut (f ≫ g) (I.comap f) p := by
  let p (i) := IsClosedImmersion.lift f (q i) (r.trans (c.le i))
  have a (i) : p i ≫ f = q i := IsClosedImmersion.lift_fac _ _ _
  have h (i) : IsClosedImmersion (p i) := by
    have : IsClosedImmersion (p i ≫ f) := by rw [a];exact c.closed i
    exact IsClosedImmersion.of_comp _ f
  have k (i) : (q i).ker.comap f = (p i).ker := by rw [← a,ProjectiveMarks.pull_kernel]
  refine ⟨p,a,h,fun i => by rw [← Category.assoc,a,c.ground],?_,?_⟩
  · intro i j n
    rw [← k,← k,← comap_sup,c.separate n,comap_top]
  rw [c.product,comap_prod]
  exact Finset.prod_congr rfl (fun i _ => k i)

end
end EPI.Incidence.Coble.OldNodes
