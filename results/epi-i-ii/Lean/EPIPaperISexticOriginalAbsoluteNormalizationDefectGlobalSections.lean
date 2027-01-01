import EPIPaperISexticOriginalAbsoluteNormalizationGlobalDefectSupport
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.Grp.Zero

/-! Actual additive global sections of the original normalization defect.
They restrict isomorphically to the original A-chart. This does not identify
a global R-action or the arithmetic genus. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj

open E0AlgebraicSpecialization
open scoped OriginalANormalizationActions
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private theorem sections_subsingleton_of_stalkZero {X : TopCat.{u}}
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (W : Opens X)
    (h : ∀ x ∈ W, IsZero (TopCat.Presheaf.stalk (X := X) F.obj x)) :
    Subsingleton (F.obj.obj (op W)) := by
  refine ⟨fun x y => TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u}) F W x y ?_⟩
  intro p hp
  exact (AddCommGrpCat.subsingleton_of_isZero (h p hp)).elim _ _

private theorem topRestriction_bijective_of_closedSupport {X : TopCat.{u}}
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (S : Set X)
    (hclosed : IsClosed S) (hSU : S ⊆ U) (hz : ∀ x ∉ S, IsZero (TopCat.Presheaf.stalk (X := X) F.obj x)) :
    Function.Bijective (F.obj.map (homOfLE (show U ≤ (⊤ : Opens X) from le_top)).op) := by
  let V : Opens X := ⟨Sᶜ, hclosed.isOpen_compl⟩
  let W : Bool → Opens X := fun b => Bool.rec U V b
  let inc (b : Bool) : W b ⟶ ⊤ := homOfLE le_top
  have hcover : (⊤ : Opens X) ≤ iSup W := by
    intro x _
    by_cases hx : x ∈ S
    · exact Opens.mem_iSup.mpr ⟨false, hSU hx⟩
    · exact Opens.mem_iSup.mpr ⟨true, hx⟩
  have hzV : Subsingleton (F.obj.obj (op V)) :=
    sections_subsingleton_of_stalkZero F V (fun p hp => hz p hp)
  have hzUV : Subsingleton (F.obj.obj (op (U ⊓ V))) :=
    sections_subsingleton_of_stalkZero F (U ⊓ V) (fun p hp => hz p ((show U ⊓ V ≤ V from inf_le_right) hp))
  have hzVU : Subsingleton (F.obj.obj (op (V ⊓ U))) :=
    sections_subsingleton_of_stalkZero F (V ⊓ U) (fun p hp => hz p ((show V ⊓ U ≤ V from inf_le_left) hp))
  constructor
  · intro x y hxy
    apply F.eq_of_locally_eq' W ⊤ inc hcover x y
    intro i
    cases i
    · exact hxy
    · exact hzV.elim _ _
  · intro y
    let sf : ∀ b : Bool, F.obj.obj (op (W b)) := fun b => Bool.rec (motive := fun b =>
      F.obj.obj (op (W b))) y 0 b
    have hs : TopCat.Presheaf.IsCompatible F.obj W sf := by
      intro i j
      cases i <;> cases j
      · rfl
      · exact hzUV.elim _ _
      · exact hzVU.elim _ _
      · rfl
    obtain ⟨s, hs, _⟩ := F.existsUnique_gluing' W ⊤ inc hcover sf hs
    exact ⟨s, hs false⟩

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalNormalizationDefectAdditiveSheaf :
    TopCat.Sheaf AddCommGrpCat.{u} (LiteralSexticQuotientProj K) :=
  ⟨originalNormalizationDefectAdditivePresheaf K,
    (literalOriginalAbsNormalizationDefect K).isSheaf⟩

theorem originalNormalizationDefect_globalRestrictionToA_bijective :
    Function.Bijective ((originalNormalizationDefectAdditivePresheaf K).map
      (homOfLE (show literalSexticQuotientY0Open K ≤ ⊤ from le_top)).op) := by
  let F := originalNormalizationDefectAdditiveSheaf K
  let S := originalNormalizationDefectGlobalSupport K
  let U := literalSexticQuotientY0Open K
  exact topRestriction_bijective_of_closedSupport F U S
    (originalNormalizationDefectGlobalSupport_isClosed K)
    (originalNormalizationDefectGlobalSupport_subset_A K)
    (fun p hp => not_not.mp hp)

/-- Same restriction map on the actual global additive sections, with the
same original A as target; no auxiliary support-sheaf constructed. -/
def originalNormalizationDefect_globalRestrictionToA :
    ((originalNormalizationDefectAdditivePresheaf K).obj (op ⊤)) ≃+
      ((originalNormalizationDefectAdditivePresheaf K).obj
        (op (literalSexticQuotientY0Open K))) :=
  AddEquiv.ofBijective
    ((originalNormalizationDefectAdditivePresheaf K).map
      (homOfLE (show literalSexticQuotientY0Open K ≤ ⊤ from le_top)).op).hom
    (originalNormalizationDefect_globalRestrictionToA_bijective K)

end EPIPaperISexticProj
