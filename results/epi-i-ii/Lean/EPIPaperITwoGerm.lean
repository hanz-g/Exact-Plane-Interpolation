import EPIPaperITwoAxesPatch

/-! Embed the split affine node into the fibre product of the two local rings. -/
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
open MvPolynomial
variable {R : Type u} [CommRing R]

open TauCeti.NodeAlgebra TauCeti

abbrev germ (K : Type u) [Field K] := algebraMap (Aff K) (Disk K)

theorem germ_inj (K : Type u) [Field K] : Function.Injective (germ K) :=
  IsLocalization.injective _ (origin K).primeCompl_le_nonZeroDivisors

def includeXY (K : Type u) [Field K] : XY K →+* Node K :=
  let f := (germ K).comp (RingHom.fst (Aff K) (Aff K))
  let g := (germ K).comp (RingHom.snd (Aff K) (Aff K))
  ((f.prod g).comp (restriction K)).codRestrict (patch _ _) fun x => by
    change residue0 K (germ K (restriction K x).1) = residue0 K (germ K (restriction K x).2)
    rw [germ,residue0_map,residue0_map,(equal_value x).1,(equal_value x).2]

theorem include_inj (K : Type u) [Field K] : Function.Injective (includeXY K) := by
  intro x y h
  exact restriction_injective K (Prod.ext
    (germ_inj K (congrArg (fun p : Node K => p.val.1) h))
    (germ_inj K (congrArg (fun p : Node K => p.val.2) h)))

theorem node_unit (z : Node K) (h : residue0 K z.val.1 ≠ 0)
    (l : IsUnit z.val.1) (r : IsUnit z.val.2) : IsUnit z := by
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp l
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp r
  have e : residue0 K a = residue0 K b := by
    apply mul_left_cancel₀ h
    rw [← map_mul,ha,show residue0 K z.val.1 = residue0 K z.val.2 from z.property,
      ← map_mul,hb]
  exact isUnit_iff_exists_inv.mpr ⟨⟨(a,b),e⟩,Subtype.ext (Prod.ext ha hb)⟩

end
end EPI.Incidence.Coble.TwoBranches
