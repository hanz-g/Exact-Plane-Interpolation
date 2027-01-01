import EPIPaperICommonNormalDirectionsCharts093

/-! I, 2.6. The actual conormal middle term and Kodaira–Spencer transition. -/

namespace EPI.Incidence.NormalDirections
noncomputable section
set_option autoImplicit false
open TrivSqZeroExt
open scoped DualNumber
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

section
/-! I, 2.6. The conormal of the base in the actual square quotient. -/
variable (x : A)

/-- Ideal of the curve as a closed subscheme of the trivial thickening. -/
def thickIdeal : Ideal (DualNumber A) :=
  (equationIdeal x).comap (fstHom A A A).toRingHom

theorem thick_iff (z : DualNumber A) :
    z ∈ thickIdeal x ↔ fst z ∈ equationIdeal x := Iff.rfl

theorem vertical_mem (r : A) : inr r ∈ thickIdeal x :=
  (thick_iff x _).mpr (by rw [fst_inr]; exact Ideal.zero_mem _)

/-- The vertical coefficient of a quadratic error vanishes on the curve. -/
theorem quadratic_error {z : DualNumber A} (h : z ∈ thickIdeal x ^ 2) :
    snd z ∈ equationIdeal x := by
  rw [sq] at h
  refine Submodule.mul_induction_on (C := fun y => snd y ∈ equationIdeal x) h ?_ ?_
  · intro a ha b hb
    rw [DualNumber.snd_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ((thick_iff x a).mp ha))
      (Ideal.mul_mem_left _ _ ((thick_iff x b).mp hb))
  · intro a b ha hb
    rw [snd_add]
    exact Ideal.add_mem _ ha hb

def vertical : A →ₗ[A] (thickIdeal x).Cotangent where
  toFun r := (thickIdeal x).toCotangent ⟨inr r, vertical_mem x r⟩
  map_add' a b := by
    rw [← map_add]
    apply congrArg
    exact Subtype.ext (inr_add A a b)
  map_smul' a b := by
    change _ = a • (thickIdeal x).toCotangent ⟨inr b, vertical_mem x b⟩
    rw [← IsScalarTower.algebraMap_smul (DualNumber A) a ((thickIdeal x).toCotangent _)]
    rw [← map_smul]
    apply congrArg
    apply Subtype.ext
    exact (inl_mul_inr a b).symm

theorem vertical_zero (r : A) :
    vertical x r = 0 ↔ r ∈ equationIdeal x := by
  change (thickIdeal x).toCotangent ⟨inr r, vertical_mem x r⟩ = 0 ↔ _
  rw [Ideal.toCotangent_eq_zero]
  constructor
  · intro h
    simpa using quadratic_error x h
  · intro hr
    rw [sq]
    change inr r ∈ thickIdeal x * thickIdeal x
    have u := Ideal.mul_mem_mul
      ((thick_iff x (inl r)).mpr (by rw [fst_inl]; exact hr)) (vertical_mem x 1)
    rwa [inl_mul_inr,smul_eq_mul,mul_one] at u

/-- Inclusion of the conormal of the base, with its actual residue ring. -/
def verticalInclusion : (A ⧸ equationIdeal x) →ₗ[A] (thickIdeal x).Cotangent :=
  (equationIdeal x).liftQ (vertical x) (fun r h => (vertical_zero x r).mpr h)

theorem vertical_injective : Function.Injective (verticalInclusion x) := by
  rw [injective_iff_map_eq_zero]
  intro r
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
  exact fun h => Ideal.Quotient.eq_zero_iff_mem.mpr ((vertical_zero x a).mp h)
end

section
/-! I, 2.6. Local splitting of the conormal sequence, including exactness. -/
variable (x : A)

def reduceConormal : (thickIdeal x).Cotangent →ₗ[A] (equationIdeal x).Cotangent :=
  Ideal.mapCotangent _ _ (fstHom A A A) (fun _ h => h)

/-- The local trivialization canonically splits the conormal row. -/
def splitConormal : (equationIdeal x).Cotangent →ₗ[A] (thickIdeal x).Cotangent :=
  Ideal.mapCotangent _ _ (inlAlgHom A A A) (fun _ h => h)

theorem reduce_split : Function.RightInverse (splitConormal x) (reduceConormal x) := by
  intro q
  obtain ⟨a,rfl⟩ := (equationIdeal x).toCotangent_surjective q
  rfl

theorem reduce_vertical (q : A ⧸ equationIdeal x) :
    reduceConormal x (verticalInclusion x q) = 0 := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective q
  change reduceConormal x ((thickIdeal x).toCotangent ⟨inr r, vertical_mem x r⟩) = 0
  exact (equationIdeal x).toCotangent.map_zero

theorem decompose_conormal (z : thickIdeal x) :
    (thickIdeal x).toCotangent z =
      splitConormal x (reduceConormal x ((thickIdeal x).toCotangent z)) +
      verticalInclusion x (onCurve x (snd z.val)) := by
  change _ = (thickIdeal x).toCotangent
    ⟨inl (fst z.val), (thick_iff _ _).mpr z.property⟩ +
    (thickIdeal x).toCotangent ⟨inr (snd z.val), vertical_mem x _⟩
  rw [← map_add]
  apply congrArg
  apply Subtype.ext
  change z.val = inl (fst z.val) + inr (snd z.val)
  apply TrivSqZeroExt.ext <;> simp

theorem conormal_exact : Function.Exact (verticalInclusion x) (reduceConormal x) := by
  intro q
  constructor
  · obtain ⟨z,rfl⟩ := (thickIdeal x).toCotangent_surjective q
    intro h
    refine ⟨onCurve x (snd z.val), ?_⟩
    have d := decompose_conormal x z
    rwa [h,map_zero,zero_add,eq_comm] at d
  · rintro ⟨r,rfl⟩
    exact reduce_vertical x r
end

section
/-! I, 2.6. Kodaira–Spencer as the off-diagonal entry of conormal transport. -/
variable (x : A) (g : DualNumber A →ₐ[k] DualNumber A)
  (h : ∀ z, fst (g z) = fst z) (e : g ε = ε)

/-- Transport of the *actual* middle term induced by the change of chart. -/
def transportConormal : (thickIdeal x).Cotangent →ₗ[k] (thickIdeal x).Cotangent :=
  Ideal.mapCotangent _ _ g (by
    intro z hz
    change g z ∈ thickIdeal x
    rwa [thick_iff,h,← thick_iff])

include e in
theorem transport_vertical (q : A ⧸ equationIdeal x) :
    transportConormal x g h (verticalInclusion x q) = verticalInclusion x q := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective q
  have t : g (inr r) = inr r := by
    apply TrivSqZeroExt.ext
    · exact h _
    · rw [transition_value g h e, fst_inr, map_zero, add_zero]
  change (thickIdeal x).toCotangent ⟨g (inr r), _⟩ =
    (thickIdeal x).toCotangent ⟨inr r, _⟩
  exact congrArg _ (Subtype.ext t)

theorem transport_reduces (q : (thickIdeal x).Cotangent) :
    reduceConormal x (transportConormal x g h q) = reduceConormal x q := by
  obtain ⟨z,rfl⟩ := (thickIdeal x).toCotangent_surjective q
  change (equationIdeal x).toCotangent ⟨fst (g z.val), _⟩ =
    (equationIdeal x).toCotangent ⟨fst z.val, _⟩
  exact congrArg _ (Subtype.ext (h z.val))

/-- The off-diagonal entry of the transition matrix in the two local
splittings. This also computes it on an arbitrary representative of
the conormal line, so it is independent of an equation modulo squares. -/
theorem off_diagonal (a : equationIdeal x) :
    let q := splitConormal x ((equationIdeal x).toCotangent a)
    transportConormal x g h q = q +
      verticalInclusion x (onCurve x (transitionDerivation g h a.val)) := by
  let z : thickIdeal x := ⟨g (inl a.val), (thick_iff x _).mpr
    (by rw [h,fst_inl]; exact a.property)⟩
  have d := decompose_conormal x z
  have p : reduceConormal x ((thickIdeal x).toCotangent z) =
      (equationIdeal x).toCotangent a := by
    change (equationIdeal x).toCotangent ⟨fst (g (inl a.val)), _⟩ = _
    exact congrArg _ (Subtype.ext (h (inl a.val)))
  rw [p] at d
  exact d

/-- Reading the extension against the equation gives precisely the
normal projection, with no sign ambiguity for this transition order. -/
theorem read_extension (q : A ⧸ equationIdeal x) :
    let t := splitConormal x ((equationIdeal x).toCotangent ⟨x,Ideal.subset_span rfl⟩)
    transportConormal x g h t = t + verticalInclusion x q ↔
      onCurve x (transitionDerivation g h x) = q := by
  dsimp only
  rw [off_diagonal,add_right_inj,(vertical_injective x).eq_iff]
end

end
end EPI.Incidence.NormalDirections
