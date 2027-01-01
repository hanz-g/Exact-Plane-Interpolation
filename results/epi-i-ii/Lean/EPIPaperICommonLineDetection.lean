import EPIPaperICommonFiniteSmoothing

/-! A single nonempty trivializing open detects global sections of a line bundle. -/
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

variable {Z : X.Opens}



theorem nonempty_of_section {a : Γ(X,U)} (ha : a ≠ 0) : Nonempty U := by
  by_contra h
  apply ha
  apply TopCat.Presheaf.IsSheaf.section_ext X.IsSheaf
  intro x hx
  exact (h ⟨⟨x,hx⟩⟩).elim

variable [IsIntegral X]

theorem line_detects (L : InvertibleSheaf X) : Detects L.obj := by
  let A := {U : X.Opens // Nonempty (LineFrame L.obj U)}
  apply detects_basis (fun U : A => U.val)
  · apply Opens.isBasis_iff_nbhd.mpr
    intro O x hx
    obtain ⟨U,_,h,k,r⟩ := line_affine L hx
    exact ⟨U,⟨⟨U,r⟩,rfl⟩,h,k⟩
  intro U O i n s t g
  have : Nonempty O.val := n
  obtain ⟨e⟩ := U.property
  obtain ⟨x,rfl⟩ := e.at_self.surjective s
  obtain ⟨y,rfl⟩ := e.at_self.surjective t
  rw [Scheme.Modules.map_smul,Scheme.Modules.map_smul] at g
  exact congrArg (fun r : Γ(X,U.val) => r • e.section₀)
    (map_injective_of_isIntegral X i ((e.frame O.val i).injective g))

theorem LineFrame.read_injective {L : InvertibleSheaf X} (e : LineFrame L.obj U)
    (n : Nonempty U) : Function.Injective e.read :=
  e.synthesis.symm.injective.comp (line_detects L U.leTop n)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
