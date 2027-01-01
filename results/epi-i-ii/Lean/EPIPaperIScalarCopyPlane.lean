import EPIEllipticTateLineChangeIncidence

/-! Base change moves every coordinate, every line and both incidence tests along a single field embedding. The original algebraic sections stay fixed. -/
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

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}
variable {F : Type*} [NormedField F] [CompleteSpace F] [CharZero F] [IsUltrametricDist F]
    [Algebra F S] {q p A B : Fˣ} {G R : LineBundleClass X} (u : FrameUnits S)
variable {E : InvertibleSheaf X}
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
variable {hq : ‖(q:F)‖ < 1} {v : Fˣ}
variable {F' S' : Type*} [NormedField F'] [CompleteSpace F'] [CharZero F']
    [IsUltrametricDist F'] [Field S'] [Algebra K S'] [Algebra F' S'] {c}


def LineAtlas.EquationData.copyTo (d : c.EquationData S x hq p A)
    (f : F →+* F') (hf : Continuous f)
    (g : S →+* S') (k : ∀ x, g (algebraMap K S x) = algebraMap K S' x)
    (l : ∀ x, g (algebraMap F S x) = algebraMap F' S' (f x))
    (w : ‖((Units.map f.toMonoidHom q : F'ˣ) : F')‖ < 1) :
    c.EquationData S' x w (Units.map f.toMonoidHom p) (Units.map f.toMonoidHom A) where
  Z := PowerSeries.map g d.Z
  U := PowerSeries.map g d.U
  V := PowerSeries.map g d.V
  a z := g (d.a z)
  b z := g (d.b z)
  d z := g (d.d z)
  read z := by
    have j : g.comp (algebraMap K S) = algebraMap K S' := RingHom.ext k
    have u := congrArg (PowerSeries.map g) (d.read z)
    rw [← RingHom.comp_apply,← PowerSeries.map_comp,j] at u
    simpa only [PowerSeries.smul_eq_C_mul,map_mul,map_add,PowerSeries.map_C] using u
  eqn := by
    have j := congrArg (PowerSeries.map g) d.eqn
    simpa only [map_mul,map_pow,map_add,PowerSeries.map_C,l,
      continuous_four hq f hf w,continuous_six hq f hf w] using! j
  fst := by
    rw [PowerSeries.constantCoeff_map,PowerSeries.constantCoeff_map,d.fst,map_mul,l,
      map_tateUniformizationX f hf q p hq]
    rfl
  snd := by
    rw [PowerSeries.constantCoeff_map,PowerSeries.constantCoeff_map,d.snd,map_mul,l,
      map_tateUniformizationY f hf q p hq]
    rfl
  infinity y v z m := by rw [d.infinity y v z m,map_zero]
  residual y v z m := by
    rw [← map_inv]
    exact incident_base hq hf g l (d.residual y v z m)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
