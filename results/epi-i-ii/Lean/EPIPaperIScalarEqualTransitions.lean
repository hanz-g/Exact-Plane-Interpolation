import EPIPaperICommonApplicationSimpleAtlas

/-! A common transition function allows one to transport a section by copying its coordinates on each open. -/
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


theorem transitions (p : LineFrame T U) (p' : LineFrame T O) (f : O ⟶ U) :
    ∃ a, p.transition p' f a := by
  obtain ⟨w,h⟩ := p'.at_self.2 (p.restrict f).section₀
  exact ⟨w,h.symm⟩

theorem LineFrame.transition.read (h : b.transition b' f a) (s : Γ(T,⊤)) :
    b'.read s = a * X.presheaf.map f.op (b.read s) := by
  rw [LineFrame.read_eq]
  have w : U.leTop.op ≫ f.op = O.leTop.op := Subsingleton.elim _ _
  rw [← w,Functor.map_comp,ConcreteCategory.comp_apply,(b.read_eq s _).mp rfl,
    Scheme.Modules.map_smul]
  change _ • (b.restrict f).section₀ = _
  rw [show (b.restrict f).section₀ = _ from h,← mul_smul,mul_comm]

theorem copy_piece (h : b.transition b' f a) (k : e.transition e' f a)
    (s : Γ(T,⊤)) :
    V.presheaf.map f.op (b.read s • e.section₀) = b'.read s • e'.section₀ := by
  rw [Scheme.Modules.map_smul,h.read]
  change _ • (e.restrict f).section₀ = _
  rw [show (e.restrict f).section₀ = _ from k,← mul_smul,mul_comm]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
