import EPI.SeamCommonOpenAmbient

/-! Avoidance on the front polynomial chart is scheme-theoretic avoidance of every marked section. -/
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
open EPI.Incidence.Coble.NormalBase

theorem avoids_front {G : ParameterOpen.Piece K} (d : Separated (specialList e))
    (h : SplitSections.Avoids (NormalBase.avoid e (.plain .front)) G.t) :
    Set.range (toAffine G ≫ JacobianOpen.cut G.eqn ≫ ProjectiveMarks.front K) ⊆
      Set.range (outside (specialList e)).ι := by
  rw [← Category.assoc,reads]
  rintro _ ⟨x,rfl⟩
  refine ⟨⟨_,?_⟩,rfl⟩
  change _ ∉ ((centre (specialList e)).support : Set (ProjectiveMarks.Plane K))
  rw [ProjectiveMarks.support d,Set.mem_iUnion]
  rintro ⟨j,y,t⟩
  have m : atMark (specialList e j) y = LineScheme.pull (ParameterOpen.project G) x :=
    (ProjectiveMarks.front K).isOpenEmbedding.injective t
  have a : eval (specialList e j) G.t = 0 := by
    apply h
    exact ⟨ordered j,mark_at e j⟩
  have b : G.t ∈ (atMark (specialList e j) y).asIdeal := by
    change eval _ G.t ∈ y.asIdeal
    rw [a]
    exact y.asIdeal.zero_mem
  rw [m] at b
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ b (ParameterOpen.t_unit G))

theorem center_plane {U : ParameterOpen.Window e V.equation} (r : U.index = .plain .front)
    (Q : Quartics (Marked.point e)) (i : Fin 2) :
    (FiberEquation.sextic V).comap (ProjectiveMarks.front K) =
      Hypersurface.principal (U.piece Q i).eqn := by
  have a : (U.piece Q i).eqn = Coble.affine V.equation := by
    change LocalDisk.residualBase U.fast = _
    rw [U.chart.equation,r,curve,PlaneOverlap.front]
  rw [a,FiberEquation.sextic,FiberEquation.read]

end
end EPI.Incidence.Coble.CommonOpen
