import EPIPaperIScalarLocalPoleTest

/-! A local pole test identifies this particular triple as the full ordered cubic basis. No dimension or spanning condition on its image is used. -/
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

variable (o : PoleTest K S v E)

include o in
theorem PoleTest.independent [IsIntegral X] (nz : v 0 ≠ 0) : LinearIndependent K v := by
  obtain ⟨a,g⟩ := o.twice
  obtain ⟨d,t,f⟩ := o.simple
  have n : Nonempty o.domain := nonempty_of_section (show d ≠ 0 from
    fun e => t (by rw [e,map_zero]))
  have m : o.f.read (v 0) ≠ 0 := by
    intro r
    apply nz
    apply o.f.read_injective n
    rw [r]
    simp [LineFrame.read]
  apply LinearIndependent.of_comp (readScaled K o.f 1)
  have l : (readScaled K o.f 1) ∘ v = o.f.read ∘ v := by
    funext i
    change (1:Γ(X,o.domain)) * o.f.read (v i) = o.f.read (v i)
    rw [one_mul]
  rw [l]
  exact pole_independence (o.f.read ∘ v) o.ρ m o.top o.pt t g f

def PoleTest.basis [IsIntegral X] (nz : v 0 ≠ 0) (d : finrank K Γ(H.obj,⊤) = 3)
    (o : PoleTest K S v E) : Basis (Fin 3) K Γ(H.obj,⊤) :=
  Basis.mk (o.independent nz)
    ((o.independent nz).span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin,d])).ge

theorem PoleTest.basis_eq [IsIntegral X] (nz : v 0 ≠ 0) (d : finrank K Γ(H.obj,⊤) = 3) :
    ⇑(o.basis nz d) = v := Basis.coe_mk _ _

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
