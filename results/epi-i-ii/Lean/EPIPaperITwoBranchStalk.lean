import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import EPIPaperIRulingGeometric

/-! Scheme-theoretic unions of the two families of components on the special fibre. -/
namespace EPI.Incidence.Coble.TwoBranches
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}}
variable {I J : X.IdealSheafData} {x : X}

theorem stalk_inf (I J : X.IdealSheafData) (x : X) :
    (I ⊓ J).stalkIdeal x = I.stalkIdeal x ⊓ J.stalkIdeal x := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let V : X.affineOpens := ⟨U, hU⟩
  let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  let := V.property.isLocalization_stalk ⟨x, hxU⟩
  have hg : algebraMap Γ(X, V) (X.presheaf.stalk x) =
      (X.presheaf.germ V.val x hxU).hom :=
    X.presheaf.stalk_open_algebraMap ⟨x, hxU⟩
  simp only [stalkIdeal_eq_map _ V x hxU, ideal_inf, Pi.inf_apply, ← hg]
  exact IsLocalization.map_inf (V.property.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl _ _ _

theorem stalk_finite {α : Type*} [Finite α] (p : α → X.IdealSheafData) (x : X) :
    (⨅ i, p i).stalkIdeal x = ⨅ i, (p i).stalkIdeal x := by
  classical
  have aux (s : Finset α) :
      (⨅ i ∈ s, p i).stalkIdeal x = ⨅ i ∈ s, (p i).stalkIdeal x := by
    induction s using Finset.induction_on with
    | empty => simp [stalkIdeal_top]
    | insert i s _ ih => simp only [Finset.iInf_insert, stalk_inf, ih]
  let := Fintype.ofFinite α
  simpa using aux Finset.univ

end
end EPI.Incidence.Coble.TwoBranches
