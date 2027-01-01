import EPI.RosterField
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Keep only the algebraic p-adic coordinates. This gives a ring
with a fixed reduction and an embedding into any algebraically closed
field of characteristic zero, independently of its cardinality. -/
namespace EPI.Roster
open Polynomial PaperIFiveSextic PaperISexticLift EPIPaperISexticProj
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime1021⟩

theorem quotient_alg (i : Fin 2) : IsAlgebraic ℚ (inc (roster.quotient i)) := by
  refine ⟨quarticPoly ℚ,?_,?_⟩
  · intro e
    have a := congrArg (eval 0) e
    rw [at_quartic,eval_zero] at a
    norm_num [quartic] at a
  · have g : quartic (inc (roster.quotient i)) = 0 := roster.quotient_E0 inc (i,0)
    simpa only [quarticPoly,quartic,map_pow,map_mul,map_sub,map_add,map_ofNat,map_one,
      aeval_X] using g

theorem seed_alg (i : Fin 2) : IsAlgebraic ℚ (inc (roster.seed i)) := by
  have h := quotient_alg i
  have a : IsAlgebraic ℚ (U (inc (roster.quotient i))) :=
    h.mul (((isAlgebraic_one.add h).add (h.pow 2)).add (h.pow 3))
  have e : inc (roster.seed i)^5 * U (inc (roster.quotient i)) = 1 := by
    simpa only [map_pow,U,map_mul,map_add,map_one] using congrArg inc (roster.seed_relation i)
  apply IsAlgebraic.of_pow (by decide : 0 < 5)
  rw [eq_inv_of_mul_eq_one_left e]
  exact a.inv

theorem rotation_alg (j : Fin 5) : IsAlgebraic ℚ (inc (roster.rotation j)) := by
  apply IsAlgebraic.of_pow (by decide : 0 < 5)
  rw [← map_pow,roster.rotation_fifth,map_one]
  exact isAlgebraic_one

abbrev A := algebraicClosure ℚ Frac
def O : Subring R := A.toSubfield.toSubring.comap inc
abbrev reduce : O →+* F := π.comp O.subtype

theorem mem_O {z : R} : z ∈ O ↔ IsAlgebraic ℚ (inc z) :=
  mem_algebraicClosure_iff

def toAlg : O →+* A := (inc.comp O.subtype).codRestrict A (fun z => z.property)

theorem toAlg_injective : Function.Injective toAlg :=
  fun _ _ e => Subtype.ext (injective (congrArg (fun z : A => (z : Frac)) e))

def model : ActualE0FiveLiftRoster O reduce where
  seed i := ⟨roster.seed i,mem_O.mpr (seed_alg i)⟩
  quotient i := ⟨roster.quotient i,mem_O.mpr (quotient_alg i)⟩
  rotation j := ⟨roster.rotation j,mem_O.mpr (rotation_alg j)⟩
  seed_relation i := Subtype.ext (roster.seed_relation i)
  quotient_quartic i := Subtype.ext (roster.quotient_quartic i)
  rotation_fifth j := Subtype.ext (roster.rotation_fifth j)
  seed_residue i := roster.seed_residue i
  mate_residue i := roster.mate_residue i
  rotation_residue j := roster.rotation_residue j

variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]

def embed : O →+* K := (IsAlgClosed.lift (R := ℚ) (S := A) (M := K)).toRingHom.comp toAlg

theorem embed_injective : Function.Injective (embed K) :=
  (IsAlgClosed.lift (R := ℚ) (S := A) (M := K)).injective.comp toAlg_injective

theorem model_separated :
    Function.Injective (fun t => (embed K (model.branch t))^2) :=
  model.branch_square_injective (embed K) (embed_injective K)

theorem model_pair (i : ActualE0PairIndex) :
    let a := embed K (model.left i)
    let b := embed K (model.right i)
    (a^6+a)*b^2=(b^6+b)*a^2 ∧ (89*a^5+1)*b^2=(89*b^5+1)*a^2 := by
  dsimp only
  rw [model.right_parameter (embed K)]
  exact originalPair _ _ (model.left_E0 (embed K) i) (model.quotient_E0 (embed K) i)

end
end EPI.Roster
