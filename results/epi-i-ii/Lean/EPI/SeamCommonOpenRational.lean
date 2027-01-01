import EPI.SeamCommonOpenSheet

/-! Specialize the front generic point away from the marks and lift any point in a parameter piece. -/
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
variable {z : Fin 2 → K}

theorem nonempty (G : ParameterOpen.Piece K) (a : eval z G.eqn = 0)
    (t : eval z G.t ≠ 0) (u : eval z G.d ≠ 0) :
    Nonempty (Sheet G).carrier := by
  have k : ∀ r ∈ Ideal.span {G.eqn}, eval z r = 0 := fun r h =>
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (show G.eqn ∈ RingHom.ker (eval z) from RingHom.mem_ker.mpr a)) h : r ∈ RingHom.ker (eval z))
  let π := Ideal.Quotient.lift (Ideal.span {G.eqn}) (eval z) k
  have b : IsUnit (π (ParameterOpen.cut G)) := by
    change IsUnit (eval z (G.t * G.d))
    rw [map_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero t u)
  let φ : ParameterOpen.Surface G →+* K := IsLocalization.Away.lift _ b
  exact ⟨Spec.map (CommRingCat.ofHom φ) (fieldPoint K)⟩

theorem ordinary [CharZero K] [IsAlgClosed K] (d : Separated (specialList e))
    (l : Equation (Marked.point e) F) :
    ∃ z : Fin 2 → K, eval z (Coble.affine F) = 0 ∧ ¬ SplitSections.excluded e .front z := by
  have h := (affine_sextic e l).2
  have t := IntegralFiber.outside_marks (v:=site (Marked.point e)) d h
  obtain ⟨z,a,r⟩ := in_open (ProjectiveMarks.front K ⁻¹ᵁ outside (specialList e))
    (x:=IntegralFiber.primePoint h) t
  refine ⟨z,(atCoord_mem _ _).mp (a (Ideal.subset_span (Set.mem_singleton _))),fun b => ?_⟩
  exact r (SmoothFiber.in_center (i:=.front) (z:=z) (v:=site (Marked.point e))
    d (SmoothFiber.as_mark (CenterMeet.chart_not_zero _ _) b))

end
end EPI.Incidence.Coble.CommonOpen
