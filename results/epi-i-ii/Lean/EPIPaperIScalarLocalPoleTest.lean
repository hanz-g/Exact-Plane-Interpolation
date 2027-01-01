import EPIPaperIScalarPoleFiltration

/-! One local test supplies both the rank of the net and the entire incidence pencil at infinity. Only the generator of the single marked divisor is used. -/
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
variable {v : Fin 3 → Γ(H.obj,⊤)}

structure PoleTest (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (S : Type*) [Field S] [Algebra K S] (v : Fin 3 → Γ(H.obj,⊤))
    (E : InvertibleSheaf X) where
  domain : X.Opens
  f : LineFrame H.obj domain
  b : LineFrame E.obj domain
  ρ : Γ(X,domain) →ₐ[K] S
  t : Γ(E.obj,⊤)
  u : t ≠ 0
  pt : ρ (b.read t) = 0
  top : ρ (f.read (v 2)) ≠ 0
  twice : (b.read t)^2 ∣ f.read (v 0)
  simple : ∃ d, ρ d ≠ 0 ∧ f.read (v 1) = b.read t * d

theorem PoleTest.mark (o : PoleTest K S v E) :
    MarkedFibre K v E (none : Mark S) := by
  obtain ⟨a,g⟩ := o.twice
  obtain ⟨d,_,f⟩ := o.simple
  refine ⟨_,o.f,o.b,o.ρ,o.t,o.u,o.pt,?_,?_,o.top⟩
  · rw [g,map_mul,map_pow,o.pt,zero_pow (by decide : 2 ≠ 0),zero_mul]
  · rw [f,map_mul,o.pt,zero_mul]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
