import EPIPaperICommonSymmetricReadTop

/-! Construct regular frames of the actual line bundles around every point, and a canonical one for the distinguished unit. -/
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

def unitFrame (U : X.Opens) : LineFrame (𝟙_ X.Modules) U where
  section₀ := (1 : Γ(X,U))
  frame := by
    intro Z i
    change Function.Bijective fun r : Γ(X,Z) => r * X.presheaf.map i.op (1 : Γ(X,U))
    simp
    exact Function.bijective_id

theorem line_around (L : InvertibleSheaf X) (x : X) :
    ∃ O : X.Opens, x ∈ O ∧ Nonempty (LineFrame L.obj O) := by
  obtain ⟨O,e,h⟩ := L.obj.exists_mem_trivialization x
  refine ⟨O,h,⟨⟨L.obj.trivializationGenerator e,?_⟩⟩⟩
  intro Z i
  rw [Function.bijective_iff_existsUnique]
  intro s
  obtain ⟨r,hr,e'⟩ := L.obj.existsUnique_eq_smul_map_trivializationGenerator e i s
  exact ⟨r,hr.symm,fun a h' => e' a h'.symm⟩

theorem line_affine (L : InvertibleSheaf X) {x : X} (hx : x ∈ U) :
    ∃ O : X.Opens, IsAffineOpen O ∧ x ∈ O ∧ O ≤ U ∧ Nonempty (LineFrame L.obj O) := by
  obtain ⟨C,hc,⟨l⟩⟩ := line_around L x
  obtain ⟨O,a,h,k⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ C ⊓ U from ⟨hc,hx⟩)
  exact ⟨O,a,h,k.trans inf_le_right,⟨l.restrict (homOfLE (k.trans inf_le_left))⟩⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
