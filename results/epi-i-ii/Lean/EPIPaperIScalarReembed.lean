import EPIPaperIScalarCopyPlane

/-! The algebraic field may be re-embedded by the same substitution that changes the period. There is no second geometric model to choose. -/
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
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}
variable {F : Type*} [NormedField F] [CompleteSpace F] [CharZero F] [IsUltrametricDist F]
    [Algebra F S] {q p A B : Fˣ} {G R : LineBundleClass X} (u : FrameUnits S)
variable {E : InvertibleSheaf X}
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
variable {hq : ‖(q:F)‖ < 1} {v : Fˣ}
variable {F' S' : Type*} [NormedField F'] [CompleteSpace F'] [CharZero F']
    [IsUltrametricDist F'] [Field S'] [Algebra F' S']


def LineAtlas.Carries (S : Type*) [Field S] [Algebra F S] (x : ℕ) (q p A : Fˣ) : Prop :=
  ∃ (_ : Algebra K S) (h : ‖(q:F)‖ < 1), Nonempty (c.EquationData S x h p A)

variable {c}

omit [Algebra K S] [CharZero F] [CharZero F'] in
theorem LineAtlas.Carries.transfer (d : c.Carries S x q p A)
    (f : F →+* F') (hf : Continuous f) (g : S →+* S')
    (l : ∀ x, g (algebraMap F S x) = algebraMap F' S' (f x))
    (w : ‖((Units.map f.toMonoidHom q : F'ˣ) : F')‖ < 1) :
    c.Carries S' x (Units.map f.toMonoidHom q)
      (Units.map f.toMonoidHom p) (Units.map f.toMonoidHom A) := by
  obtain ⟨a,h,⟨t⟩⟩ := d
  let i := (g.comp (algebraMap K S)).toAlgebra
  refine ⟨i,w,?_⟩
  let _ := i
  exact ⟨t.copyTo f hf g (fun _ => rfl) l w⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
