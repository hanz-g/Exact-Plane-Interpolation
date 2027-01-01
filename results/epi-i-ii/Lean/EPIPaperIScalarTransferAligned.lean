import EPIPaperIScalarAlignedFrames
import EPIEllipticScalarPureKernel

/-! Aligning isomorphic degree-one frames preserves the last projection of the scalar kernel. The nonconstant part is handled by the staircase, the constant part by rescaling over the ground field. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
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

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

variable {O : X.Opens} {V : X.Modules}
    {b : LineFrame T U} {b' : LineFrame T O} {e : LineFrame V U} {e' : LineFrame V O}
    {f : O ⟶ U} {a : Γ(X,O)}
variable (j : P.obj ≅ M.obj)


variable {s : ℕ → ℤ}
open PowerSeries (constantCoeff)

theorem LineAtlas.lift_aligned (w : Stair m s)
    (x : scalarSections P M L m)
    (t : x ∈ LinearMap.ker ((c.aligned j).matrix m s)) :
    ∃ y ∈ LinearMap.ker (c.matrix m s), y (Fin.last m) = x (Fin.last m) := by
  obtain ⟨r,h,u⟩ := c.ratio (m:=m) j
  let a := (constantCoeff r)⁻¹
  have z : constantCoeff r ≠ 0 := (h.map constantCoeff).ne_zero
  have d := (mem_jets _ _ ((c.aligned j).rows m) x).mp t
  let y : scalarSections P M L m := fun i => a^i.val • x i
  have f : c.rows m y = fun i => (c.aligned j).rows m x i * Scalar.adjusted r ^ i.val := by
    funext i
    change c.read i (a^i.val • x i) = (c.aligned j).read i (x i) * _
    rw [_root_.map_smul,u i,PowerSeries.smul_eq_C_mul,map_pow,Scalar.adjusted,mul_pow]
    unfold a
    ring
  have o : PowerSeries.X ∣ Scalar.adjusted r - 1 := by
    simp [PowerSeries.X_dvd_iff,adjusted_value z]
  have v : y ∈ LinearMap.ker (c.matrix m s) := by
    apply (mem_jets _ _ (c.rows m) y).mpr
    rw [f]
    exact d.diag _ PowerSeries.X_ne_zero o (weights_monotone w)
  refine ⟨(a ^ m)⁻¹ • y, Submodule.smul_mem _ _ v, ?_⟩
  change (a^m)⁻¹ • a^m • x (Fin.last m) = _
  exact inv_smul_smul₀ (pow_ne_zero _ (inv_ne_zero z)) _

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
