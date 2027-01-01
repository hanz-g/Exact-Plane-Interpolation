import EPIPaperICommonNormalDirectionsObstructions093
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! I 2.6. The cotangent dual and dual-number points are mutually inverse. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open Module IsLocalRing
open scoped Classical
universe u
open TrivSqZeroExt
attribute [-instance] TrivSqZeroExt.algebra' TrivSqZeroExt.module

section
/-! Paper I, Proposition 2.6. A tangent vector from a dual-number point. -/
variable {R : Type*} [CommRing R] [IsRegularLocalRing R]
  (φ : R →+* DualNumber (ResidueField R))
  (h₀ : ∀ x, (φ x).fst = residue R x)

/-- Restrict the first-order coefficient to the maximal ideal.
The residue hypothesis gives linearity even before choosing a
coefficient field. -/
def firstCoefficient (h₀ : ∀ x, (φ x).fst = residue R x) :
    maximalIdeal R →ₗ[R] ResidueField R where
  toFun x := (φ x).snd
  map_add' x y := by rw [Submodule.coe_add,map_add,snd_add]
  map_smul' r x := by
    change (φ (r * x)).snd = r • (φ x).snd
    rw [map_mul,snd_mul,h₀,h₀,(residue_eq_zero_iff _).mpr x.property,
      MulOpposite.op_zero,zero_smul,add_zero,smul_eq_mul,Algebra.smul_def,
      ResidueField.algebraMap_eq]

theorem firstCoefficient_sq (x y : maximalIdeal R) :
    firstCoefficient φ h₀ (x * y) = 0 := by
  change (φ (x.val * y.val)).snd = 0
  rw [map_mul,snd_mul,h₀,h₀,(residue_eq_zero_iff _).mpr x.property,
    (residue_eq_zero_iff _).mpr y.property,MulOpposite.op_zero,zero_smul,zero_smul,add_zero]

def directionOf : Module.Dual (ResidueField R) (CotangentSpace R) :=
  let g := Ideal.Cotangent.lift (firstCoefficient φ h₀) (firstCoefficient_sq φ h₀)
  { g.toAddMonoidHom with
    map_smul' := fun a x => by
      obtain ⟨r,rfl⟩ := residue_surjective a
      change g (residue R r • x) = residue R r • g x
      rw [← ResidueField.algebraMap_eq,algebraMap_smul,algebraMap_smul,map_smul] }
end

section
/-! Paper I, Proposition 2.6. Dual-number points over a coefficient field. -/
variable {R : Type*} [CommRing R] [IsRegularLocalRing R]
  (φ : R →+* DualNumber (ResidueField R))
  (h₀ : ∀ x, (φ x).fst = residue R x)
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))

/-- Dual points over the chosen coefficient field are exactly the
cotangent dual. Both inverses are proved on actual elements. -/
theorem tangentMap_directionOf (h : ∀ a, (φ (s a)).snd = 0) :
    tangentMap s hs (directionOf φ h₀) = φ := by
  ext x
  · exact (h₀ x).symm
  · change (φ (x - s (residue R x))).snd = (φ x).snd
    rw [map_sub,snd_sub,h,sub_zero]

theorem tangentMap_snd (v : Module.Dual (ResidueField R) (CotangentSpace R))
    (a : ResidueField R) : (tangentMap s hs v (s a)).snd = 0 := by
  have u : variation s hs (s a) = 0 := Subtype.ext (by
    change s a - s (residue R (s a)) = 0
    rw [hs _,sub_self])
  change tangentValue v (variation s hs (s a)) = 0
  rw [u,map_zero]

theorem directionOf_tangentMap (v : Module.Dual (ResidueField R) (CotangentSpace R)) :
    directionOf (tangentMap s hs v) (fun _ => rfl) = v := by
  ext x
  obtain ⟨x,rfl⟩ := (maximalIdeal R).toCotangent_surjective x
  change (tangentMap s hs v x).snd = _
  rw [tangent_entry,snd_inr]
end

end
end EPI.Incidence.NormalDirections.Nested
