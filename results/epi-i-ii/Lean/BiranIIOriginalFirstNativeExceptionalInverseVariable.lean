/-
Local fractions and sheaf gluing are adapted from
TauCeti.AlgebraicGeometry.Blowup.TwistingSheaf (Apache-2.0).
Here only the existing finite native Rees atlas is used.
-/
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
import TauCeti.RingTheory.ReesAlgebra.Grading
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! The global inverse-parameter section of the pinned twisting sheaf
on the original finite native Rees cover. This is not an assertion that
the parameter is invertible in the structure sheaf on the exceptional
locus. -/
namespace BiranII.OriginalFirstNativeExceptionalInverseVariable
open CategoryTheory AlgebraicGeometry Opposite
open Polynomial reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {A : Type u} [CommRing A] (J : Ideal A)

def firstNativeExceptionalInverseVariableChart (a : J) :
    (Proj (grade J)).Opens :=
  Proj.basicOpen (grade J) (monomialDegreeOne a.property)

/-- The literal degree minus one fraction \(a/(aT)\). -/
def firstNativeExceptionalInverseVariableLocal (a : J) :
    Γ(Proj.twistingSheaf (grade J) (-1), firstNativeExceptionalInverseVariableChart J a) :=
  Proj.twistingSheaf.const (i := 1) (j := 0) (by decide)
    (gradeZeroEquiv J a : reesAlgebra J) (monomialDegreeOne a.property)
    (gradeZeroEquiv J a).property (monomialDegreeOne_mem_grade a.property) _ le_rfl

theorem actual_first_native_exceptional_inverse_variable_overlap (a b : J) :
    (Proj.twistingSheaf (grade J) (-1)).presheaf.map (homOfLE inf_le_left).op
        (firstNativeExceptionalInverseVariableLocal J a) =
      (Proj.twistingSheaf (grade J) (-1)).presheaf.map (homOfLE inf_le_right).op
        (firstNativeExceptionalInverseVariableLocal J b) := by
  apply Proj.twistingSheaf.ext
  intro z
  let := z.val.isPrime
  simp only [Proj.twistingSheaf.res_apply, firstNativeExceptionalInverseVariableLocal]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  apply Subtype.ext
  simp [coe_gradeZeroEquiv, coe_monomialDegreeOne, C_mul_monomial, mul_comm]

variable {ι : Type w} (x : ι → A) (hx : ∀ i, x i ∈ J)
variable (hJ : Ideal.span (Set.range x) = J)

include hJ in
theorem actual_first_native_exceptional_inverse_variable_exists :
    ∃ s : Γ(Proj.twistingSheaf (grade J) (-1), ⊤), ∀ i : ι,
      (Proj.twistingSheaf (grade J) (-1)).presheaf.map
          (firstNativeExceptionalInverseVariableChart J ⟨x i, hx i⟩).leTop.op s =
        firstNativeExceptionalInverseVariableLocal J ⟨x i, hx i⟩ := by
  let U := fun i : ι => firstNativeExceptionalInverseVariableChart J ⟨x i, hx i⟩
  let F := Proj.twistingSheaf (grade J) (-1)
  have hU : (⨆ i, U i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (grade J) (fun i : ι => monomialDegreeOne (hx i))
      (irrelevant_eq_span_monomialDegreeOne hJ).le
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (Proj (grade J)))
    U ⊤ (fun i => (U i).leTop) hU.ge
    (fun i => firstNativeExceptionalInverseVariableLocal J ⟨x i, hx i⟩)
    (fun i l => actual_first_native_exceptional_inverse_variable_overlap J ⟨x i, hx i⟩ ⟨x l, hx l⟩)
  exact ⟨s, hs⟩

include x hx hJ in
/-- The glued actual global section, determined by the original native generators. -/
def firstNativeExceptionalInverseVariable : Γ(Proj.twistingSheaf (grade J) (-1), ⊤) :=
  (actual_first_native_exceptional_inverse_variable_exists J x hx hJ).choose

theorem actual_first_native_exceptional_inverse_variable_on_chart (i : ι) :
    (Proj.twistingSheaf (grade J) (-1)).presheaf.map
        (firstNativeExceptionalInverseVariableChart J ⟨x i, hx i⟩).leTop.op
          (firstNativeExceptionalInverseVariable J x hx hJ) =
      firstNativeExceptionalInverseVariableLocal J ⟨x i, hx i⟩ :=
  (actual_first_native_exceptional_inverse_variable_exists J x hx hJ).choose_spec i

end
end BiranII.OriginalFirstNativeExceptionalInverseVariable
