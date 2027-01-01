import EPIPaperIScalarSectionsThrough

/-! A comparison of the single plane system |3O| at the crossing. Each section has one theta partner for all incidences. Only twelve coefficients of each expansion enter the data. -/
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
local notation "PS" => PowerSeries S
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}
variable {F : Type*} [NormedField F] [CompleteSpace F] [CharZero F] [IsUltrametricDist F]
    [Algebra F S] {q p A B : Fˣ} {G R : LineBundleClass X} (u : FrameUnits S)
variable {E : InvertibleSheaf X}
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)

def FrameUnits.base (u : FrameUnits S) (K : Type*) [Field K] [Algebra K S] :
    PowerSeries K →+* PowerSeries S :=
  u.φ.toRingHom.comp (PowerSeries.map (algebraMap K S))

theorem FrameUnits.base_order {a : PowerSeries K} (h : AtOrder d a) (l : d ≤ 1) :
    AtOrder d (u.base K a) := by
  apply h.rebase l
  · simpa [FrameUnits.base] using u.pointed
  · simpa [FrameUnits.base] using u.parameter

def LineAtlas.originRead := c.expand (c.d.powLine 3)

structure LineAtlas.CubicReading (q p : Fˣ) where
  scale : PSˣ
  partner : Γ((powerLine M 3).obj,⊤) → PowerSeries S
  member : ∀ z, partner z ∈ whole S q p ((-1)^3) 3
  jets : ∀ z, ProductTest.project S 12 (scale.val * u.base K (c.originRead z)) = ProductTest.project S 12 (partner z)

variable {c u} (l : c.CubicReading u q p)

def LineAtlas.CubicReading.AtPoint (G : LineBundleClass X) (B : Fˣ) : Prop :=
  ∃ (E : InvertibleSheaf X) (f : LineFrame E.obj c.domain) (s : Γ(E.obj,⊤))
    (b : PowerSeries S) (i : ℕ), LineBundleClass.mk E = G ∧ E.eulerDegree K = 1 ∧
    i ≤ 1 ∧ AtOrder i (c.expand f s) ∧ b ∈ whole S q p B 1 ∧ AtOrder i b ∧
    ∀ z, ThroughSection E (powerLine M 3) s z →
      ∃ y ∈ whole S q p ((-1)^3/B) 2, l.partner z = b*y

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
