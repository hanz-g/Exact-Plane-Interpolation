import EPIPaperICommonNodeTwistedInterpolation
import EPIPaperICommonFibrePrescribedConductor

/-! I, §7.5. A primitive morphism on the normalization with primitive twisted local descent and arbitrary direction on the third marked neighbourhood. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V T : X.Modules}
    {m : ℕ} (g : Y ⟶ X)


section
/-! On the normalization the primitive map realizes actual twisted conductor conditions at two nodes and a marked jet at a fifth point. -/
open Polynomial TauCeti.AlgebraicGeometry Presented EPI.FastChain.Interpolation
open EPI.Incidence.Coble.TwistedNode
namespace SplitChart

variable {K : Type u} [Field K] {O : X.Opens} {d e : ℕ}
    {B : InvertibleSheaf X} {a : SplitChart K B.obj V U} {b : SplitChart K B.obj V O}
    (s t : NodeFrame K Bool)

theorem Transition.with_nodes [V.IsQuasicoherent] [Infinite K]
    (h : a.Transition b d e) (cover : U ⊔ O = ⊤) (hd : 7 ≤ d) (he : 7 ≤ e)
    (hs : ∃ j, s.R j = 0) (ht : ∃ j, t.R j = 0)
    (x : Option (Fin 4) → K) (inj : Function.Injective x)
    {q r : Polynomial K} (z : q.eval (x none) ≠ 0 ∨ r.eval (x none) ≠ 0) :
    ∃ (j : B.obj ⟶ V) (f p : Polynomial K), FibreNonzero (B:=B) j ∧
      a.Displays j f p ∧ b.Displays j (reflect d f) (reflect e p) ∧ s.Both t x f p ∧
      (Polynomial.X - C (x none)) ^ 3 ∣ f - q ∧
      (Polynomial.X - C (x none)) ^ 3 ∣ p - r := by
  obtain ⟨f,p,u,v,w,k⟩ := s.interpolate t hs ht x inj z hd he
  obtain ⟨j,l,m,n⟩ := Transition.free_map (B:=B) h cover u
  exact ⟨j,f,p,n,l,m,k,v,w⟩

end SplitChart
end

section
/-! The prescribed line on the marked thickening can be given in any frame, simultaneously with primitive twisted descent on both completed nodes. -/
open Polynomial TauCeti.AlgebraicGeometry Presented EPI.FastChain.Interpolation
open EPI.Incidence.Coble.TwistedNode
namespace SplitChart

variable {K : Type u} [Field K] {O : X.Opens} {d e : ℕ}
    {B : InvertibleSheaf X} {a : SplitChart K B.obj V U} {b : SplitChart K B.obj V O}
    (s t : NodeFrame K Bool)

theorem Transition.twisted_direction [V.IsQuasicoherent] [Infinite K]
    (h : a.Transition b d e) (cover : U ⊔ O = ⊤) (hd : 7 ≤ d) (he : 7 ≤ e)
    (hs : ∃ j, s.R j = 0) (ht : ∃ j, t.R j = 0)
    (x : Option (Fin 4) → K) (inj : Function.Injective x)
    (w : Pair V U) (I : Ideal Γ(X,U)) (proper : I ≠ ⊤)
    (gen : I = Ideal.span {a.φ (Polynomial.X - C (x none))})
    (residue : Function.Surjective ((Ideal.Quotient.mk I).comp a.φ)) :
    ∃ (j : B.obj ⟶ V) (f p : Polynomial K), FibreNonzero (B:=B) j ∧
      a.Displays j f p ∧ b.Displays j (reflect d f) (reflect e p) ∧ s.Both t x f p ∧
      w.repr (j.app U a.v.section₀) true ∈ I^3 := by
  have u : a.φ (Polynomial.X - C (x none)) ∈ I := by
    rw [gen]
    exact Ideal.subset_span (Set.mem_singleton _)
  have l := PrescribedDirection.jet_surjective I a.φ gen residue 3
  obtain ⟨q,r,z,k⟩ := PrescribedDirection.representative a.b w I a.φ (x none)
    (m:=3) (by decide) proper u l
  obtain ⟨j,f,p,n,c,v,y,j₁,j₂⟩ := Transition.with_nodes (B:=B) s t h cover hd he hs ht x inj z
  refine ⟨j,f,p,n,c,v,y,?_⟩
  rw [show j.app U a.v.section₀ = _ from c]
  exact mark_transfer a.φ I 3 a.b w u j₁ j₂ k

end SplitChart
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
