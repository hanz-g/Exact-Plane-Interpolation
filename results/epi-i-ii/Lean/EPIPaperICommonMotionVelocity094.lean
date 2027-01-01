import EPIPaperICommonMotionRestriction094
import EPIPaperICommonNormalDirectionsLogExact094

/-! I 2.6. Restriction on velocity coordinates, its kernel and surjectivity. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow EPI.Incidence.Coble.NormalPencil
open EPI.Incidence.NormalDirections.Tangent
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open CategoryTheory.Limits
open scoped AlgebraicGeometry Classical
universe u
variable {X Y : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Reading the velocities on the direct sum of exceptional curves. -/
variable {ι : Type*} (E : ι → X.IdealSheafData)

abbrev slots (j : ι × Fin 2) := imageOfUnit (E j.1).subschemeι

abbrev axesOn (M : X.Modules) :=
  ∀ j : ι × Fin 2, unitLine (E j.1).subscheme ⟶
    (Scheme.Modules.pullback (E j.1).subschemeι).obj M

variable [HasBiproduct (slots E)] {M : X.Modules} (a : axesOn E M)

/-- Collecting the evaluations of the ambient vector field on the
two cotangent coordinates pulled back to each exceptional curve. -/
def sample : functional M ⟶ ⨁ (slots E) :=
  biproduct.lift (fun j => readCovector (E j.1).subschemeι M (a j))

theorem sample_slot (j : ι × Fin 2) :
    sample E a ≫ biproduct.π (slots E) j = readCovector (E j.1).subschemeι M (a j) :=
  biproduct.lift_π _ _

def slotValue (j : ι × Fin 2) (y : (E j.1).subscheme) :
    (⨁ (slots E)).presheaf.stalk ((E j.1).subschemeι y) →+
      (E j.1).subscheme.presheaf.stalk y :=
  (readUnit (E j.1).subschemeι y).comp
    ((biproduct.π (slots E) j).stalkₗ ((E j.1).subschemeι y)).toAddMonoidHom

variable [M.IsFinitePresentation]
  [∀ i, ((Scheme.Modules.pullback (E i).subschemeι).obj M).IsFinitePresentation]

theorem sample_value (j : ι × Fin 2) (y : (E j.1).subscheme)
    (v : (functional M).presheaf.stalk ((E j.1).subschemeι y))
    (z : M.presheaf.stalk ((E j.1).subschemeι y))
    (eq : (a j).stalkₗ y (unitStalkLinearEquiv y 1) = pullGerm (E j.1).subschemeι y M z) :
    slotValue E j y ((sample E a).stalkₗ ((E j.1).subschemeι y) v) =
      (E j.1).subschemeι.stalkMap y (dualAt M _ v z) := by
  let x := (E j.1).subschemeι y
  change readUnit (E j.1).subschemeι y
    (((biproduct.π (slots E) j).stalkₗ x ∘ₗ (sample E a).stalkₗ x) v) = _
  rw [← Hom.stalkₗ_comp,sample_slot]
  exact readCovector_stalk _ M (a j) y v z eq
end

section
/-! Paper I, Proposition 2.6. Local freedom of the velocities on disjoint exceptional curves. -/
variable {ι : Type*} [Fintype ι] (E : ι → X.IdealSheafData) [HasBiproduct (slots E)]

def onlyThrough (i : ι) (x : X) : Prop :=
  ∀ j : ι, x ∈ Set.range (E j).subschemeι → j = i

theorem no_slots (x : X) (away : ∀ i : ι, x ∉ Set.range (E i).subschemeι) :
    Subsingleton ((⨁ (slots E)).presheaf.stalk x) :=
  ⟨fun u v => biproduct_stalk_ext (slots E) x u v fun j =>
    (outside (E j.1).subschemeι (InvertibleSheaf.trivial _).obj x (away j.1)).elim _ _⟩

variable (i : ι) (y : (E i).subscheme)

theorem slots_ext (unique : onlyThrough E i ((E i).subschemeι y))
    {u v : (⨁ (slots E)).presheaf.stalk ((E i).subschemeι y)}
    (h : ∀ k, slotValue E (i,k) y u = slotValue E (i,k) y v) : u = v := by
  refine biproduct_stalk_ext (slots E) _ u v ?_
  rintro ⟨j,k⟩
  by_cases a : (E i).subschemeι y ∈ Set.range (E j).subschemeι
  · obtain rfl := unique j a
    exact readUnit_injective _ _ (h k)
  · exact (outside (E j).subschemeι (InvertibleSheaf.trivial _).obj _ a).elim _ _

variable {M : X.Modules} (a : axesOn E M) [M.IsFinitePresentation]
  [∀ j, ((Scheme.Modules.pullback (E j).subschemeι).obj M).IsFinitePresentation]
  (b : Module.Basis (Fin 2) (X.presheaf.stalk ((E i).subschemeι y))
    (M.presheaf.stalk ((E i).subschemeι y)))

def chosenAxes : Prop :=
  ∀ k, (a (i,k)).stalkₗ y (unitStalkLinearEquiv y 1) =
    pullGerm (E i).subschemeι y M (b k)

theorem sample_surjective (unique : onlyThrough E i ((E i).subschemeι y))
    (matchb : chosenAxes E i y a b) :
    Function.Surjective ((sample E a).stalkₗ ((E i).subschemeι y)) := by
  intro v
  choose r hr using fun k => (E i).subschemeι.stalkMap_surjective y (slotValue E (i,k) y v)
  obtain ⟨w,hw⟩ := (dualAt M ((E i).subschemeι y)).surjective (b.constr (X.presheaf.stalk ((E i).subschemeι y)) r)
  refine ⟨w,slots_ext E i y unique fun k => ?_⟩
  rw [sample_value E a (i,k) y w (b k) (matchb k)]
  rw [hw,Module.Basis.constr_basis]
  exact hr k
end

section
/-! Paper I, Proposition 2.6. The kernel of the restriction to the velocity coordinates. -/
variable {ι : Type*} [Fintype ι] (E : ι → X.IdealSheafData) [HasBiproduct (slots E)]
variable (i : ι) (y : (E i).subscheme)
variable {M : X.Modules} (a : axesOn E M) [M.IsFinitePresentation]
  [∀ j, ((Scheme.Modules.pullback (E j).subschemeι).obj M).IsFinitePresentation]
  (b : Module.Basis (Fin 2) (X.presheaf.stalk ((E i).subschemeι y))
    (M.presheaf.stalk ((E i).subschemeι y)))

theorem sample_zero_iff (unique : onlyThrough E i ((E i).subschemeι y))
    (matchb : chosenAxes E i y a b)
    (v : (functional M).presheaf.stalk ((E i).subschemeι y)) :
    (sample E a).stalkₗ ((E i).subschemeι y) v = 0 ↔
      ∀ k, dualAt M ((E i).subschemeι y) v (b k) ∈
        (E i).stalkIdeal ((E i).subschemeι y) := by
  have hk : RingHom.ker ((E i).subschemeι.stalkMap y).hom =
      (E i).stalkIdeal ((E i).subschemeι y) := by
    rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion,(E i).ker_subschemeι]
  constructor
  · intro h k
    rw [← hk,RingHom.mem_ker]
    exact (sample_value E a (i,k) y v (b k) (matchb k)).symm.trans
      ((congrArg (slotValue E (i,k) y) h).trans (map_zero _))
  · intro h
    refine slots_ext E i y unique fun k => ?_
    have z := h k
    rw [← hk,RingHom.mem_ker] at z
    exact (sample_value E a (i,k) y v (b k) (matchb k)).trans
      (z.trans (map_zero _).symm)

theorem sample_equal_iff (unique : onlyThrough E i ((E i).subschemeι y))
    (matchb : chosenAxes E i y a b)
    (v : (functional M).presheaf.stalk ((E i).subschemeι y))
    (w : (⨁ (slots E)).presheaf.stalk ((E i).subschemeι y)) :
    (sample E a).stalkₗ ((E i).subschemeι y) v = w ↔
      ∀ k, (E i).subschemeι.stalkMap y
        (dualAt M ((E i).subschemeι y) v (b k)) = slotValue E (i,k) y w := by
  constructor
  · rintro rfl k
    exact (sample_value E a (i,k) y v (b k) (matchb k)).symm
  · intro h
    exact slots_ext E i y unique fun k =>
      (sample_value E a (i,k) y v (b k) (matchb k)).trans (h k)
end

section
/-! Paper I, Proposition 2.6. Evaluation at all centres is an epimorphism. -/
variable {ι : Type*} [Fintype ι] (E : ι → X.IdealSheafData) [HasBiproduct (slots E)]
variable {M : X.Modules} (a : axesOn E M) [M.IsFinitePresentation]
  [∀ j, ((Scheme.Modules.pullback (E j).subschemeι).obj M).IsFinitePresentation]

/-- A local basis restricting to the two chosen velocities suffices
to show the global evaluation is an epimorphism. -/
theorem sample_epi
    (h : ∀ (i : ι) (y : (E i).subscheme),
      onlyThrough E i ((E i).subschemeι y) ∧
      ∃ b, chosenAxes E i y a b) :
    Epi (sample E a) := by
  apply epi_of_stalk
  intro x
  by_cases hx : ∃ i, x ∈ Set.range (E i).subschemeι
  · obtain ⟨i,y,rfl⟩ := hx
    obtain ⟨u,b,c⟩ := h i y
    exact sample_surjective E i y a b u c
  · exact fun _ => ⟨0,(no_slots E x (not_exists.mp hx)).elim _ _⟩
end

end
end EPI.Incidence.PlaneMotion
