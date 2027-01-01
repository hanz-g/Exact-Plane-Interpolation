import EPI.SeamStrictCurveOrders

/-! Simultaneously identify both strict curves in the same chart on the same relative surface. -/
namespace EPI.Incidence.Coble.StrictCurve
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
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.PlaneOverlap
open EPIOneMarkedRees EPI.PolynomialJet Image

variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {j : Ten} {P : Fin 2 → Geometric K}
variable {D : NodeLocal.Expansion K 11} {E : NodeLocal.Expansion K 1}
variable {r s₀ : ℕ} {b : Polys (PowerSeries K)}

def Pair (V : Cover Y s) (d : Separated W) (L : ProjectiveMarks.Window W j) (i : Fin 2)
    (D : NodeLocal.Expansion K 11) (E : NodeLocal.Expansion K 1) : Prop :=
  (transform W (MovingForm.fast V)).comap (entry d L i) =
    (principal (whole D)).comap (within L i) ∧
  (transform W (MovingForm.slow V)).comap (entry d L i) =
    (principal (whole E)).comap (within L i)

theorem pair [CharZero K] (h : MovingForm.Equations V) (d : Separated W)
    (L : ProjectiveMarks.Window W j) (i : Fin 2)
    (a : RadialPair V.more.affineFast D V.more.affineSlow E (W j) i r s₀ b)
    (t : ExactOrder (v₀ j) q r) (z : ExactOrder (v₀ j) s s₀)
    (u : genericOf D = strict (v₀ j) i r q)
    (v : genericOf E = strict (v₀ j) i s₀ s) : Pair V d L i D E := by
  have f : (MovingForm.fast V).comap (front (PowerSeries K)) =
      principal (whole V.more.affineFast) := h.fast_local .front
  have g : (MovingForm.slow V).comap (front (PowerSeries K)) =
      principal (whole V.more.affineSlow) := h.slow_local .front
  exact ⟨on_entry d L i f a.fast.curve (geometric_cancel t i u),
    on_entry d L i g a.slow.curve (geometric_cancel z i v)⟩

end
end EPI.Incidence.Coble.StrictCurve
