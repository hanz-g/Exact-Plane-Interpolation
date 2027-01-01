import EPIEllipticMarkedCubicMarkedValues
import EPIPaperIScalarReembed

/-! The slow branch can be supplied directly in the six original coefficients. This input is independent of any norm or period. -/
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
open CurveEuler (HasGenus)
variable (u : FrameUnits S)
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [QuasiSeparatedSpace X]
    {s : Copies.SpecOf K ⟶ X}
    (b : s ≫ X ↘ Spec (.of K) = 𝟙 _) (h : HasGenus (X ↘ Spec (.of K)) 1)
    (D : I.IsEffectiveCartier) (a : c.Simple) (hI : D.toInvertibleSheaf.eulerDegree K = -1)
    (hP : P.eulerDegree K = 1) (hM : M.eulerDegree K = 1) (hL : L.eulerDegree K = -(x:ℤ))
variable {F : Type*} [NormedField F] [CompleteSpace F] [CharZero F] [IsUltrametricDist F]
    [Algebra F S] {q p A : Fˣ}
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}

open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
open Module LinearMap
open EPI.Elliptic.TateLine
variable {v : Fˣ} {E : InvertibleSheaf X} {hq : ‖(q:F)‖ < 1}
open EPI.Elliptic.MarkedCubic

structure LineAtlas.PrimitiveModel (S : Type*) [Field S] [Algebra K S] (x : ℕ)
    (δ : Fin 6 → S) where
  Z : PowerSeries S
  U : PowerSeries S
  V : PowerSeries S
  a : Γ((powerLine M 3).obj,⊤) → S
  b : Γ((powerLine M 3).obj,⊤) → S
  d : Γ((powerLine M 3).obj,⊤) → S
  read : ∀ z, PowerSeries.map (algebraMap K S) (c.originRead z) = a z • Z + b z • U + d z • V
  eqn : raw (PowerSeries.C ∘ δ) Z U V = 0
  xP : S
  yP : S
  fst : PowerSeries.constantCoeff U = xP * PowerSeries.constantCoeff Z
  snd : PowerSeries.constantCoeff V = yP * PowerSeries.constantCoeff Z
  other : Mark S
  infinity : ∀ y : Γ(M.obj,⊤), y ≠ 0 → ∀ z,
    ThroughSection M (powerLine M 3) y z → d z = 0
  residual : ∀ y : Γ((scalarLine P M L (x+1) 1).obj,⊤), y ≠ 0 → ∀ z,
    ThroughSection (scalarLine P M L (x+1) 1) (powerLine M 3) y z →
    vanishes other (a z) (b z) (d z)

variable {c}
def LineAtlas.PrimitiveModel.toEquation (hq : ‖(q:F)‖ < 1)
    {δ : Fin 6 → S} (m : c.PrimitiveModel S x δ)
    (g : Axes S) (hl : (g.lead:S) = δ 5)
    (he : g.change • ((tateCurveAt q hq).map (algebraMap F S)) = curve δ)
    (hp : g.locates q p m.xP m.yP) (ht : g.represents q A⁻¹ m.other) :
    c.EquationData S x hq p A where
  Z := m.Z
  U := g.first m.Z m.U
  V := g.second m.Z m.U m.V
  a z := g.initial (m.a z) (m.b z) (m.d z)
  b z := g.middle (m.b z) (m.d z)
  d z := g.last (m.d z)
  read z := (m.read z).trans (g.read m.Z m.U m.V (m.a z) (m.b z) (m.d z)).symm
  eqn := to_tate hq δ g m.Z m.U m.V hl he m.eqn
  fst := (g.point m.Z m.U m.V m.xP m.yP m.fst m.snd).1.trans
    (congrArg (· * PowerSeries.constantCoeff m.Z) hp.1)
  snd := (g.point m.Z m.U m.V m.xP m.yP m.fst m.snd).2.trans
    (congrArg (· * PowerSeries.constantCoeff m.Z) hp.2)
  infinity y u z t := (g.infinity _).mpr (m.infinity y u z t)
  residual y u z t := (g.through ht _ _ _).mpr (m.residual y u z t)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
