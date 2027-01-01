import EPIPaperIScalarCubicTaylorValues

/-! Construct the marked primitive model from a global cubic basis, its single homogeneous relation, the constant ratios at the crossing, and one ordinary fibre calculation per remaining mark. -/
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
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
open Module
open EPI.Elliptic.MarkedCubic
variable {E H J : InvertibleSheaf X}
variable {δ : Fin 6 → K}
local notation "ι" => algebraMap K S
local notation "res" => PowerSeries.constantCoeff

def LineAtlas.fromSections (c : LineAtlas K I P M L)
    (v : Module.Basis (Fin 3) K Γ((powerLine M 3).obj,⊤))
    (o : MarkedFibre K v M (none : Mark S)) {n : Mark S}
    (q : MarkedFibre K v (scalarLine P M L (x+1) 1) n)
    (h : MarkedCubic.raw (PowerSeries.C ∘ δ) (c.originRead (v 0)) (c.originRead (v 1))
      (c.originRead (v 2)) = 0) (a d : S)
    (e : ι (res (c.originRead (v 1))) = a * ι (res (c.originRead (v 0))))
    (f : ι (res (c.originRead (v 2))) = d * ι (res (c.originRead (v 0))))
    (g : finrank K Γ(M.obj,⊤) = 1)
    (r : finrank K Γ((scalarLine P M L (x+1) 1).obj,⊤) = 1) :
    c.PrimitiveModel S x (ι ∘ δ) where
  Z := c.cubicTaylor v S 0
  U := c.cubicTaylor v S 1
  V := c.cubicTaylor v S 2
  a z := ι (v.repr z 0)
  b z := ι (v.repr z 1)
  d z := ι (v.repr z 2)
  read := c.cubic_read v S
  eqn := c.cubic_equation v S h
  xP := a
  yP := d
  fst := c.cubic_residue v 1 a e
  snd := c.cubic_residue v 2 d f
  other := n
  infinity _ _ _ t := o.through (v:=v) g t
  residual _ _ _ t := q.through (v:=v) r t

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
