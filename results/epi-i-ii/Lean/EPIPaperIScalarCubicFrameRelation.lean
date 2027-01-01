import EPIPaperIScalarCubicFromSections
import EPIEllipticMarkedCubicRawTransport

/-! Check the cubic once on an arbitrary nonempty domain. Restriction, including all six coefficients, and change of local frames preserve the equation. -/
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
variable {O V : X.Opens} {δ : Fin 6 → K}
variable (v : Fin 3 → Γ(H.obj,⊤))

def LineFrame.Cubic (p : LineFrame H.obj U) (δ : Fin 6 → K) : Prop :=
  MarkedCubic.raw (algebraMap K Γ(X,U) ∘ δ) (p.read (v 0))
    (p.read (v 1)) (p.read (v 2)) = 0

theorem restrict_scalar (i : O ⟶ U) (r : K) :
    X.presheaf.map i.op (algebraMap K Γ(X,U) r) = algebraMap K Γ(X,O) r := by
  change X.presheaf.map i.op (X.presheaf.map U.leTop.op (baseRingToGlobalSections K X r)) =
    X.presheaf.map O.leTop.op (baseRingToGlobalSections K X r)
  have t : U.leTop.op ≫ i.op = O.leTop.op := Subsingleton.elim _ _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,t]

theorem LineFrame.restrict_value (p : LineFrame H.obj U) (i : O ⟶ U) (s : Γ(H.obj,⊤)) :
    (p.restrict i).read s = X.presheaf.map i.op (p.read s) := by
  have t : p.transition (p.restrict i) i 1 := by
    change (p.restrict i).section₀ = 1 • (p.restrict i).section₀
    rw [one_smul]
  rw [t.read,one_mul]

variable {v}
theorem LineFrame.Cubic.change {p : LineFrame H.obj U} (h : p.Cubic v δ)
    (f : LineFrame H.obj O) (i : O ⟶ U) : f.Cubic v δ := by
  obtain ⟨a,t⟩ := transitions p f i
  have e := congrArg (X.presheaf.map i.op).hom h
  have k : (X.presheaf.map i.op).hom ∘ (algebraMap K Γ(X,U) ∘ δ) =
      (algebraMap K Γ(X,O) ∘ δ) := funext fun j => restrict_scalar i (δ j)
  unfold Cubic at e ⊢
  rw [map_raw,k,map_zero] at e
  rw [t.read,t.read,t.read,scale_raw,e,mul_zero]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
