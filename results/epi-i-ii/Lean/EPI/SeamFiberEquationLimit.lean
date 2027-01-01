import EPI.SeamFiberEquationSpecial

/-! The special fibre consists of genuine Cartier divisors, including the common centre and the marked line. -/
namespace EPI.Incidence.Coble.FiberEquation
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
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.TotalFormula
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {j : Ten} {P : Fin 2 → Geometric K}
structure Limit (V : Cover Y s) (W : Ten → Fin 2 → PowerSeries K) : Prop where
  comparison : ∃ t, Over W PowerSeries.constantCoeff (specialList e) t ∧
    (fastIdeal V W).comap t = oldLine e * center V ^ 11 * remaining e ∧
    (slowIdeal V W).comap t = center V * ExceptionalWeight.point (specialList e) 0
  fast : (oldLine e * center V ^ 11 * remaining e).IsEffectiveCartier
  slow : (center V * ExceptionalWeight.point (specialList e) 0).IsEffectiveCartier
  sextic : (center V).IsEffectiveCartier
  line : (oldLine e).IsEffectiveCartier

theorem limit [CharZero K] [IsAlgClosed K] (a : RelativeCurve.Family V W) :
    Limit V W := by
  obtain ⟨t,h⟩ := over_special a.toGlobal
  have f := special_fast h a.toGlobal
  have s := special_slow h a.toGlobal
  have q := a.surface.change h.square
  rw [f,s] at q
  have b := q.1.isEffectiveCartier
  have c := q.2.isEffectiveCartier
  exact ⟨⟨t,h,f,s⟩,b,c,(TauCeti.isEffectiveCartier_mul_iff.mp c).1,
    (TauCeti.isEffectiveCartier_mul_iff.mp (TauCeti.isEffectiveCartier_mul_iff.mp b).1).1⟩

end
end EPI.Incidence.Coble.FiberEquation
