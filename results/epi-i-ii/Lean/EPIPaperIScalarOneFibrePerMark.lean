import EPIPaperIScalarCubicFibreMark

/-! It suffices to test one nonzero generator at the mark and evaluate three fixed sections in a single chart. The point's frame may be chosen independently of the Taylor frame. -/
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
variable (v : Module.Basis (Fin 3) K Γ(H.obj,⊤))

def MarkedFibre (K : Type u) [Field K] [X.Over (Spec (.of K))]
    {S : Type*} [Field S] [Algebra K S] (v : Fin 3 → Γ(H.obj,⊤)) (E : InvertibleSheaf X) (m : Mark S) : Prop :=
  ∃ (U : X.Opens) (f : LineFrame H.obj U) (b : LineFrame E.obj U)
    (ρ : Γ(X,U) →ₐ[K] S) (t : Γ(E.obj,⊤)), t ≠ 0 ∧ ρ (b.read t) = 0 ∧
    MarkValues m (ρ (f.read (v 0))) (ρ (f.read (v 1))) (ρ (f.read (v 2)))

variable {v}

theorem MarkedFibre.through {m : Mark S} (h : MarkedFibre K v E m)
    (d : finrank K Γ(E.obj,⊤) = 1)
    {s : Γ(E.obj,⊤)} {z : Γ(H.obj,⊤)} (w : ThroughSection E H s z) :
    vanishes m (algebraMap K S (v.repr z 0)) (algebraMap K S (v.repr z 1))
      (algebraMap K S (v.repr z 2)) := by
  obtain ⟨U,f,b,ρ,t,u,j,r⟩ := h
  have e : MarkValues m (f.fibre ρ (v 0)) (f.fibre ρ (v 1)) (f.fibre ρ (v 2)) := by
    simpa only [LineFrame.fibre_apply] using r
  rw [cubic_fibre_mark v (f.fibre ρ) e, LineFrame.fibre_apply]
  exact w.at_point f b d u ρ.toRingHom j

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
