import EPIPaperICommonNestedInfinitesimal094

/-! I 2.6. The dual-number points of the base and the fibre of each pullback. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent
open EPI.ExtRow.Thickening
open CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Finite presentation on the dual-number base. -/
variable (K : Type u) [Field K]

abbrev dualBase : Spec (CommRingCat.of (DualNumber K)) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))

abbrev origin : Spec (CommRingCat.of K) ⟶ Spec (.of (DualNumber K)) :=
  Spec.map (Thickening.reduction K)

theorem origin_base : origin K ≫ dualBase K = 𝟙 _ := by
  unfold origin dualBase
  rw [← Spec.map_comp]
  exact Spec.map_id _

theorem dual_finite : Module.Finite K (DualNumber K) := by
  let l : K × K →ₗ[K] DualNumber K :=
    (Algebra.linearMap K (DualNumber K)).coprod (TrivSqZeroExt.inrHom K K)
  apply Module.Finite.of_surjective l
  intro x
  exact ⟨(x.fst,x.snd),TrivSqZeroExt.inl_fst_add_inr_snd_eq x⟩

instance dual_fp : LocallyOfFinitePresentation (dualBase K) := by
  apply (LocallyOfFinitePresentation.SpecMap_iff _).mpr
  apply RingHom.finitePresentation_algebraMap.mpr
  have := dual_finite K
  apply Algebra.FinitePresentation.of_finiteType.mp
  infer_instance
end

section
/-! Paper I, Proposition 2.6. Pull the given family back along every dual-number tangent vector
and retain its specified central fibre. -/
variable (K : Type u) [Field K] {S : Scheme.{u}} [S.Over (Spec (.of K))]
  (s : Spec (.of K) ⟶ S) (p : Y ⟶ S)

/-- The entire tangent space as dual-number points with closed point s. -/
def Directions :=
  {v : Spec (CommRingCat.of (DualNumber K)) ⟶ S //
    (origin K ≫ v = s) ∧ (v ≫ S ↘ Spec (.of K) = dualBase K)}

variable {s} (v : Directions K s)

def total := Limits.pullback p v.val

abbrev projection : total K p v ⟶ Spec (CommRingCat.of (DualNumber K)) :=
  Limits.pullback.snd p v.val

instance total_over : (total K p v).Over (Spec (.of K)) := ⟨projection K p v ≫ dualBase K⟩

instance projection_flat [Flat p] : Flat (projection K p v) :=
  inferInstanceAs (Flat (Limits.pullback.snd p v.val))

instance total_fp [LocallyOfFinitePresentation p] :
    LocallyOfFinitePresentation (total K p v ↘ Spec (.of K)) := by
  change LocallyOfFinitePresentation (Limits.pullback.snd p v.val ≫ dualBase K)
  infer_instance

variable [X.Over (Spec (.of K))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of K)) p s)

def inclusion : X ⟶ total K p v :=
  Limits.pullback.lift r ((X ↘ Spec (.of K)) ≫ origin K)
    (by rw [b.w,Category.assoc, v.property.1])

theorem inclusion_proj :
    inclusion K p v b ≫ projection K p v = (X ↘ Spec (.of K)) ≫ origin K :=
  Limits.pullback.lift_snd _ _ _

instance inclusion_over : (inclusion K p v b).IsOver (Spec (.of K)) := by
  constructor
  change inclusion K p v b ≫ projection K p v ≫ dualBase K = _
  rw [← Category.assoc,inclusion_proj,Category.assoc,origin_base,Category.comp_id]

theorem fibre_square :
    IsPullback (inclusion K p v b) (X ↘ Spec (.of K)) (projection K p v) (origin K) := by
  refine IsPullback.of_right ?_ (inclusion_proj K p v b) (IsPullback.of_hasPullback p v.val)
  rw [v.property.1]
  have h : inclusion K p v b ≫ Limits.pullback.fst p v.val = r := Limits.pullback.lift_fst _ _ _
  rw [h]
  exact b
end

end
end EPI.Incidence.NormalDirections.Nested
