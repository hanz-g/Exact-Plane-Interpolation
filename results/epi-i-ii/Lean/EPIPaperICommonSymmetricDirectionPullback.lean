import EPIPaperICommonSymmetricDirectionActualJump
import EPIPaperICommonTopCut

/-! A test on the nonreduced closed subscheme itself, in both directions -/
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
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {D M L : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

variable {D' M' : InvertibleSheaf X} {j' : D'.obj ⟶ V} {q' : V ⟶ M'.obj}
  {z' : j' ≫ q' = 0} {e : LineFrame D.obj U} {e' : LineFrame D'.obj U}
  {b c : Pair V U} {d : ℕ}


open TauCeti.AlgebraicGeometry.Scheme.Modules

theorem frame_kills (e : LineFrame T U) (p : ⊤ ≤ U) {w : T ⟶ W}
    (r : w.app U e.section₀ = 0) : w = 0 := by
  apply Scheme.Modules.hom_ext_of_isAffineOpen
  intro O _
  ext x
  let i : O ⟶ U := homOfLE (le_top.trans p)
  obtain ⟨a,rfl⟩ := (e.frame O i).surjective x
  change w.app O (a • T.presheaf.map i.op e.section₀) = 0
  refine (((sectionsFunctor O).map w).hom.map_smul a (T.presheaf.map i.op e.section₀)).trans ?_
  change a • w.app O (T.presheaf.map i.op e.section₀) = 0
  rw [Hom.naturality_apply,r,map_zero,smul_zero]

omit [V.IsQuasicoherent] in
theorem entry_direction (t : Adapted j q e b) (t' : Adapted j' q' e' c)
    (r : j' ≫ q' = 0) (h : IsAffineOpen U) (I : X.IdealSheafData)
    (v : ((I^d).support : Set X) ⊆ U) (p : c.repr (b false) true ∈ (I.ideal ⟨U,h⟩)^d) :
    (pullback (I^d).subschemeι).map (j ≫ q') = 0 := by
  let g := (I^d).subschemeι
  have a : ⊤ ≤ g ⁻¹ᵁ U := fun x _ => v ((I^d).range_subschemeι.subset ⟨x,rfl⟩)
  apply frame_kills (e.onPreimage g) a
  obtain ⟨w,hw⟩ := t'.projects
  exact (g.pullbackSections_naturality D.obj U (j ≫ q') e.section₀).trans (by
    change g.pullbackSections M'.obj U (q'.app U (j.app U e.section₀)) = 0
    rw [t.includes,entry_on_line t' hw r,map_smulₛₗ]
    erw [scalar_zero I h d p,zero_smul])

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
