import EPI.SeamFiberEquationCompare

/-! The special fast equation is exactly the product of the line ideal and the eleventh power of the sextic ideal. -/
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
variable {A : Type u} [CommRing A] {m n r : ℕ}
variable {F G : MvPolynomial (Fin (r+1)) A}

theorem times (a : F.IsHomogeneous m) (b : G.IsHomogeneous n) :
    Hypersurface.ideal (a.mul b) = Hypersurface.ideal a * Hypersurface.ideal b := by
  symm
  apply Hypersurface.unique
  intro i
  rw [comap_mul,Hypersurface.restrict,Hypersurface.restrict]
  simp only [Hypersurface.localIdeal,Hypersurface.equation,map_mul,ExceptionalWeight.product]

theorem raised (a : F.IsHomogeneous m) (k : ℕ) :
    Hypersurface.ideal (a.pow k) = Hypersurface.ideal a ^ k := by
  symm
  apply Hypersurface.unique
  intro i
  rw [comap_pow,Hypersurface.restrict]
  simp only [Hypersurface.localIdeal,Hypersurface.equation,map_pow,ExceptionalWeight.power]

def line (K : Type u) [Field K] : (ProjectiveMarks.Plane K).IdealSheafData :=
  Hypersurface.ideal (isHomogeneous_X K (1 : Fin 3))

def sextic (V : Cover Y s) : (ProjectiveMarks.Plane K).IdealSheafData :=
  Hypersurface.ideal V.sextic.degree

theorem special_product (V : Cover Y s) :
    (MovingForm.fast V).comap (planeMap PowerSeries.constantCoeff) = line K * sextic V ^ 11 := by
  rw [MovingForm.special_fast]
  exact (times (isHomogeneous_X K (1 : Fin 3)) (V.sextic.degree.pow 11)).trans
    (congrArg (line K * ·) (raised V.sextic.degree 11))

end
end EPI.Incidence.Coble.FiberEquation
