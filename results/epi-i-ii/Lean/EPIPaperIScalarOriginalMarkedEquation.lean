import EPIPaperIScalarPencilCoincidence

/-! Pure plane input after base change. Only ordinary incidence is tested. No immersion, unit, order, pencil dimension, or coincidence has to be supplied. -/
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


structure LineAtlas.EquationData (S : Type*) [Field S] [Algebra K S] [Algebra F S]
    (x : ℕ) (hq : ‖(q:F)‖ < 1) (p A : Fˣ) where
  Z : PowerSeries S
  U : PowerSeries S
  V : PowerSeries S
  a : Γ((powerLine M 3).obj,⊤) → S
  b : Γ((powerLine M 3).obj,⊤) → S
  d : Γ((powerLine M 3).obj,⊤) → S
  read : ∀ z, PowerSeries.map (algebraMap K S) (c.originRead z) = a z • Z + b z • U + d z • V
  eqn : V^2*Z + U*V*Z = U^3 + PowerSeries.C (algebraMap F S (tateCurveAt q hq).a₄)*U*Z^2 +
    PowerSeries.C (algebraMap F S (tateCurveAt q hq).a₆)*Z^3
  fst : PowerSeries.constantCoeff U = algebraMap F S (tateUniformizationX q p) *
    PowerSeries.constantCoeff Z
  snd : PowerSeries.constantCoeff V = algebraMap F S (tateUniformizationY q p) *
    PowerSeries.constantCoeff Z
  infinity : ∀ y : Γ(M.obj,⊤), y ≠ 0 → ∀ z,
    ThroughSection M (powerLine M 3) y z → d z = 0
  residual : ∀ y : Γ((scalarLine P M L (x+1) 1).obj,⊤), y ≠ 0 → ∀ z,
    ThroughSection (scalarLine P M L (x+1) 1) (powerLine M 3) y z →
    Incident q A⁻¹ (a z) (b z) (d z)

variable {c}
def LineAtlas.EquationData.model (g : c.EquationData S x hq p A)
    (b : s ≫ X ↘ Spec (.of K) = 𝟙 _) (h : HasGenus (X ↘ Spec (.of K)) 1)
    (D : I.IsEffectiveCartier) (a : c.Simple) (hI : D.toInvertibleSheaf.eulerDegree K = -1)
    (hM : M.eulerDegree K = 1) : c.TateModel S hq p :=
  let t := fun z => Exists.intro (g.a z) (Exists.intro (g.b z) (Exists.intro (g.d z) (g.read z)))
  ⟨g.Z,g.U,g.V,⟨c.cubic_unit b h D a hI hM t g.fst g.snd,g.eqn,g.fst,g.snd,
    c.cubic_transverse b h D a hI hM t⟩,g.a,g.b,g.d,g.read⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
