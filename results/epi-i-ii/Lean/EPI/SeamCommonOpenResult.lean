import EPI.SeamCommonOpenNonempty

/-! A shared nonempty open of the glued parameter curve and the strict sextic on the actual blow-up. -/
namespace EPI.Incidence.Coble.CommonOpen
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.Saturation
open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet Image
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.JacobianOpen
open EPI.Incidence.Coble.PlaneOverlap
open EPI.Incidence.Coble.ExceptionalLine
variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div}
variable {f : Bin K} {n : ℕ} {e : FieldOfDefinition →+* K} {F : H 3 K}
variable {v₀ : Ten → Geometric K × Geometric K} {q s : Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {P : Fin 2 → Geometric K}
open EPI.Incidence.Coble.NormalBase EPI.Incidence.Coble.SmoothFiber
open EPI.Incidence.Coble.ParameterOpen
variable [CharZero K] [IsAlgClosed K]

def Shared (V : Cover Y s) (r : Resolution V) (Q : Quartics (Marked.point e)) : Prop :=
  ∃ (j : LineScheme.Label V) (t : Sheet (LineScheme.algebra Q j) ⟶ Center V),
    j.2.val.index = .plain .front ∧ Nonempty (Sheet (LineScheme.algebra Q j)).carrier ∧
    IsOpenImmersion t ∧ Realizes V (LineScheme.algebra Q j) t ∧
    IsOpenImmersion (LineScheme.includePiece r Q j) ∧
    t ≫ centerMap V = LineScheme.includePiece r Q j ≫ LineScheme.ground r Q

theorem shared (a : FiberEquation.Complete V W) (r : Resolution V)
    (Q : Quartics (Marked.point e)) : Shared V r Q := by
  obtain ⟨_,w,_⟩ := a.central.comparison
  obtain ⟨j,u,o⟩ := through_front w.apart r.toAtlas Q
  obtain ⟨t,l,b⟩ := on_sheet (V:=V) (U:=j.2.val) w.apart u Q j.1
  refine ⟨j,t,u,o,l,b,inferInstance,?_⟩
  exact (over_base b).trans (LineScheme.ground_restrict r Q j).symm

end
end EPI.Incidence.Coble.CommonOpen
