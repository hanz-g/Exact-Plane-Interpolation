import EPIPaperIScalarFaithfulAtlas
import EPIEllipticTateLineReframedTest

/-! Geometric input for the slow test. Only an inclusion, checked on one scalar line at a time, is needed. The two curves may be defined over unrelated fields with a common comparison disc. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

open EPI.Elliptic.TateLine
variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F]
    [IsTopologicalRing F] {q p a : Fˣ} {N : ℕ} {s : ℕ → ℤ}


def LineAtlas.Compared (S : Type*) [Field S] [Algebra F S]
    (q p a : Fˣ) (m N : ℕ) : Prop :=
  ∃ φ : PowerSeries K →+* PowerSeries S, PowerSeries.X ∣ φ PowerSeries.X ∧
    Function.Injective φ ∧ ∃ g r : PowerSeries S, g ≠ 0 ∧ PowerSeries.constantCoeff r ≠ 0 ∧
      ∀ (i : Fin (m+1)) (x : Γ((scalarLine P M L m i.val).obj,⊤)),
        g * (φ (c.read i x) * r^i.val) ∈ extendedLine S (germs q p (a⁻¹ * p^i.val) N)

theorem LineAtlas.matrix_injective [IsIntegral X] [QuasiSeparatedSpace X] [T2Space F]
    {S : Type*} [Field S] [Algebra F S] (d : c.Compared S q p a m N)
    (w : Stair m s) (b : ScalarKernel q p a m N s) :
    Function.Injective (c.matrix m s) := by
  obtain ⟨φ,o,e,g,r,h,v,z⟩ := d
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x y
  have t := (mem_jets _ _ (c.rows m) x).mp (LinearMap.mem_ker.mpr y)
  apply c.rows_injective m
  rw [map_zero]
  exact b.reframed w o e h v (fun j => z j (x j)) t

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
