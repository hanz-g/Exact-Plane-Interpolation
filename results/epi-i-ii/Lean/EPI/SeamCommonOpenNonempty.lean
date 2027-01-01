import EPI.SeamCommonOpenRational

/-! Select an actual nonempty front chart among the labelled pieces of the parameter line. -/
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
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CenterMeet
variable [CharZero K] [IsAlgClosed K]

theorem through_front (d : Separated (specialList e)) (b : ParameterOpen.Atlas V)
    (Q : Quartics (Marked.point e)) :
    ∃ j : LineScheme.Label V, j.2.val.index = .plain .front ∧
      Nonempty (Sheet (LineScheme.algebra Q j)).carrier := by
  obtain ⟨z,g,m⟩ := ordinary d V.sextic
  have l := b.plane .front
  obtain ⟨t,h,u⟩ := l.bridges.regular.choose_open m
  have c : eval z (NormalBase.curve e V.equation (.plain .front)) = 0 := by
    rw [NormalBase.curve,PlaneOverlap.front]
    exact g
  obtain ⟨i,p⟩ := NormalBase.two_opens Q V.sextic (s:=.plain .front) m c
  let U : ParameterOpen.Window e V.equation := ⟨.plain .front,_,_,l,t,h⟩
  refine ⟨⟨i,U,.plain .front⟩,rfl,nonempty _ (z:=z) ?_ u p⟩
  change eval z (LocalDisk.residualBase (swift V .front)) = 0
  rwa [l.equation]

end
end EPI.Incidence.Coble.CommonOpen
