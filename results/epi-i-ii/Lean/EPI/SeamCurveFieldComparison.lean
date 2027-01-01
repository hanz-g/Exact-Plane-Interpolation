import EPI.SeamCurveFieldUnique

/-! The actual strict sextic is uniquely isomorphic over the field to the glued center with its chosen open chart. -/
namespace EPI.Incidence.Coble.CurveField
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div}
variable {f : Bin K} {n : ℕ} {e : FieldOfDefinition →+* K} {F : H 3 K}
variable {v₀ : Ten → Geometric K × Geometric K} {q s : Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {P : Fin 2 → Geometric K}
variable [CharZero K] [IsAlgClosed K]

def Compatible (V : Cover Y s) (r : Resolution V) (Q : Quartics (Marked.point e)) : Prop :=
  ∃ (j : LineScheme.Label V) (t : Sheet (LineScheme.algebra Q j) ⟶ CommonOpen.Center V),
    j.2.val.index = .plain .front ∧ Nonempty (Sheet (LineScheme.algebra Q j)).carrier ∧
    IsOpenImmersion t ∧ Realizes V (LineScheme.algebra Q j) t ∧
    ∃! E : CommonOpen.Center V ≅ LineScheme.center r Q,
      E.hom ≫ LineScheme.ground r Q = centerMap V ∧ t ≫ E.hom = LineScheme.includePiece r Q j

theorem compatible (a : FiberEquation.Complete V W) (r : Resolution V)
    (Q : Quartics (Marked.point e)) : Compatible V r Q := by
  obtain ⟨j,t,u,o,l,b,c,h⟩ := shared a r Q
  have : IsIntegral (CommonOpen.Center V) := IntegralFiber.integral_center a
  have := LineScheme.center_integral r Q
  have := SmoothFiber.center_smooth a
  have := SmoothFiber.center_proper V
  have := ProperBridge.proper_center r Q
  have := ProperBridge.smooth_center r Q
  exact ⟨j,t,u,o,l,b,unique (centerMap V) (LineScheme.ground r Q) t
    (LineScheme.includePiece r Q j) h⟩

end
end EPI.Incidence.Coble.CurveField
