import EPIPaperICommonSymmetricExceptional

/-! Local geometric data independent of degree in the symmetric algebra, the contact orders and the cutoff. The two kinds of patch are projective and radial. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {π : V ⟶ M.obj} {z : j ≫ π = 0}
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal FastCurve EPIOneMarkedRees EPI.PolynomialJet
open EPIShared.ActualAtSitesMatrix BiranII Bridge Smoothing Seam MarkedSlice
open CentralJets PlaneBlowup
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K} {D A : Div}
variable {Y : Actual v A f} {σ : TestRow A → K} {q p a c : ℕ} {I : X.IdealSheafData}

def PatchEquation (Y : Actual v A f) (D : Div) (σ : TestRow A → K)
    {C B : Chart j π T} (φ : Coord f →+* Γ(X,C.domain)) (g : Transition C B U) : Prop :=
  let θ := (baseMap g.toRef).comp φ
  let ρ := baseMap g.toLocal
  (∃ r y : Γ(X,U), r * y = 1 ∧ Reciprocal θ ρ y ∧
      g.lead = r^f.totalDegree ∧ g.off = 0 ∧ g.twist = r^D.1.toNat) ∨
    Radial Y D σ θ ρ g.lead g.off g.twist

structure Atlas (j : 𝟙_ X.Modules ⟶ V) (π : V ⟶ M.obj) (T : X.Modules)
    (I : X.IdealSheafData) (Y : Actual v A f) (D : Div) (s : Bin K)
    (σ : TestRow A → K) where
  ref : Chart j π T
  inside : (I.support : Set X) ⊆ ref.domain
  φ : Coord f →+* Γ(X,ref.domain)
  faithful : Function.Injective φ
  cross : φ (res f s) ∈ I.ideal ⟨ref.domain,ref.affine⟩
  cover : ∀ x : X, x ∉ ref.domain →
    ∃ (B : Chart j π T) (_ : x ∈ B.domain) (U : X.Opens) (g : Transition ref B U),
      PatchEquation Y D σ φ g

theorem continues_space (E : Atlas j π T I Y D s σ) (w : space Y D s σ q p a c m) :
    Continues E.ref (E.φ ∘ w.val) := by
  intro x hx
  obtain ⟨B,h,U,g,t⟩ := E.cover x hx
  refine ⟨B,h,U,g,?_⟩
  rcases t with ⟨r,y,k,l,b,n,d⟩|p
  · rw [b,n,d]
    exact reciprocal_shift l k w.property.1.1
  exact radial_shift p w.property.2

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
