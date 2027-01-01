import EPI.BranchRegular

/-! The reciprocal-quartic ratio gives both roots of the branch polynomial
and a signed identity for its derivative. All three divisions are exact
integer identities, before specializing any residue field. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
open PaperISexticLift
variable {R : Type*} [CommRing R]

def branchForm (z t : R) :=
  704969*z^4 - 60611492*z^3*t - 62005410*z^2*t^2 - 60658484*z*t^3 + t^4

def diffForm (z t : R) :=
  2819876*z^3 - 181834476*z^2*t - 124010820*z*t^2 - 60658484*t^3

def H (z : R) := branchForm z 1
def H' (z : R) := diffForm z 1

set_option maxHeartbeats 1200000 in
theorem branch_left {z r : R} (hz : z * U r = 1) (hr : quartic r = 0) :
    H z = 0 := by
  unfold H
  rw [← hz]
  let q := r^12 + 91*r^11 + 8014*r^10 + 705242*r^9 + 1402735*r^8 + 2115714*r^7 +
    3502243*r^6 + 3510162*r^5 + 2836431*r^4 + 2820410*r^3 + 1425958*r^2 + 720811*r + 704969
  suffices branchForm z (z * U r) = z^4 * q * quartic r by rw [this,hr,mul_zero]
  unfold branchForm U quartic q
  ring

set_option maxHeartbeats 1200000 in
theorem branch_right {z r : R} (hz : z * U r = 1) (hr : quartic r = 0) :
    H (r^5*z) = 0 := by
  unfold H
  rw [← hz]
  let q := 704969*r^16 + 720811*r^15 + 1425958*r^14 + 2820410*r^13 + 2836431*r^12 +
    3510162*r^11 + 3502243*r^10 + 2115714*r^9 + 1402735*r^8 + 705242*r^7 +
    8014*r^6 + 91*r^5 + r^4
  suffices branchForm (r^5*z) (z * U r) = z^4 * q * quartic r by rw [this,hr,mul_zero]
  unfold branchForm U quartic q
  ring

set_option maxHeartbeats 1200000 in
theorem branch_sign {z r : R} (hz : z * U r = 1) (hr : quartic r = 0) :
    r^2 * H' z + H' (r^5*z) = 0 := by
  unfold H'
  rw [← hz]
  let q := 2819876*r^11 + 2836252*r^10 + 4262388*r^9 + 8445388*r^8 + 7083332*r^7 +
    7083332*r^6 + 8445388*r^5 + 4262388*r^4 + 2836252*r^3 + 2819876*r^2
  suffices r^2 * diffForm z (z * U r) + diffForm (r^5*z) (z * U r) =
      z^3 * q * quartic r by rw [this,hr,mul_zero]
  unfold diffForm U quartic q
  ring

variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]

theorem all_roots (e : Contact) : H (coords K e ^ 5) = 0 := by
  rcases e with ⟨g,i,s⟩
  have hz := model.left_E0 (embed K) (i,g)
  have hr := model.quotient_E0 (embed K) (i,g)
  cases s
  · exact branch_left hz hr
  change H ((embed K (model.right (i,g)))^5) = 0
  rw [model.right_parameter,mul_pow]
  exact branch_right hz hr

theorem signed_roots (g : Fin 5) (i : Fin 2) :
    let a := coords K (g,i,false)
    let b := coords K (g,i,true)
    a^4 * H' (a^5) * b^6 + b^4 * H' (b^5) * a^6 = 0 := by
  let a := embed K (model.left (i,g))
  let r := embed K (model.quotient i)
  have eq : coords K (g,i,true) = r*a := model.right_parameter (embed K) (i,g)
  have h : r^2 * H' (a^5) + H' (r^5 * a^5) = 0 :=
    branch_sign (model.left_E0 (embed K) (i,g)) (model.quotient_E0 (embed K) (i,g))
  dsimp only
  rw [eq,show coords K (g,i,false) = a from rfl,mul_pow r a 5]
  linear_combination r^4 * a^10 * h

end
end EPI.Roster.Direct
