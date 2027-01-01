import EPIPaperIScalarCopyCoordinates

/-! Comparing an aligned pair of frames with arbitrary ones gives powers of a single unit at the mark. -/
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

variable {O : X.Opens} {V : X.Modules}
    {b : LineFrame T U} {b' : LineFrame T O} {e : LineFrame V U} {e' : LineFrame V O}
    {f : O ⟶ U} {a : Γ(X,O)}
variable (j : P.obj ≅ M.obj)


theorem LineFrame.self_transition (b : LineFrame V U) : b.transition b (𝟙 U) 1 := by
  change V.presheaf.map (𝟙 U).op b.section₀ = (1 : Γ(X,U)) • b.section₀
  rw [op_id,CategoryTheory.Functor.map_id,one_smul]
  rfl

theorem LineAtlas.ratio :
    ∃ r : PowerSeries K, IsUnit r ∧
      ∀ (i : Fin (m+1)) (x : Γ((scalarLine P M L m i.val).obj,⊤)),
        c.read i x = r^i.val * (c.aligned j).read i x := by
  obtain ⟨a,h⟩ := ((c.p.via j).restrict (𝟙 c.domain)).ratio c.d
  refine ⟨c.t.taylor c.b (a : Γ(X,c.domain)),a.isUnit.map _,?_⟩
  intro i x
  have z : (c.p.via j).transition c.d (𝟙 c.domain) a := h
  have e := (scalar_basis_change c.p.self_transition z c.l.self_transition m i.val).read x
  rw [one_pow,one_mul,mul_one,op_id,CategoryTheory.Functor.map_id] at e
  change c.t.taylor c.b ((scalarBasis c.p c.d c.l m i.val).read x) = _
  rw [e,map_mul,map_pow]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
