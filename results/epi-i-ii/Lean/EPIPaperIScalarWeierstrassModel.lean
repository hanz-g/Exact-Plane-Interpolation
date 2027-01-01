import EPIEllipticTateLineTateIncidence

/-! The algebraic input is an equation in the algebraic completion, a line expansion and two incidences. It contains no choice of theta sections or change of formal parameter. -/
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
variable {hq : ‖(q:F)‖ < 1} {v : Fˣ}


def discUnits (σ : PS ≃ₐ[S] PS) : FrameUnits S :=
  ⟨σ.toAlgHom,Binary.image_variable σ,by
    have e := map_dvd σ (Binary.image_variable σ.symm)
    rw [AlgEquiv.apply_symm_apply] at e
    exact e,1,1,1⟩

structure LineAtlas.TateModel (S : Type*) [Field S] [Algebra K S] [Algebra F S]
    (hq : ‖(q:F)‖ < 1) (p : Fˣ) where
  Z : PowerSeries S
  U : PowerSeries S
  V : PowerSeries S
  disc : OnDisc S hq p Z U V
  a : Γ((powerLine M 3).obj,⊤) → S
  b : Γ((powerLine M 3).obj,⊤) → S
  d : Γ((powerLine M 3).obj,⊤) → S
  read : ∀ z, PowerSeries.map (algebraMap K S) (c.originRead z) = a z • Z + b z • U + d z • V

variable {c}
variable (g : c.TateModel S hq p)

def LineAtlas.TateModel.Mark (G : LineBundleClass X) (v : Fˣ) : Prop :=
  ∃ (E : InvertibleSheaf X) (f : LineFrame E.obj c.domain) (s : Γ(E.obj,⊤)) (i : ℕ),
    LineBundleClass.mk E = G ∧ E.eulerDegree K = 1 ∧ i ≤ 1 ∧ AtOrder i (c.expand f s) ∧
    (i = 1 ↔ cl q p = cl q v) ∧
    ∀ z, ThroughSection E (powerLine M 3) s z → Incident q v (g.a z) (g.b z) (g.d z)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
