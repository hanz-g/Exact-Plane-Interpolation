import EPI.VaryGradient

/-! The simple first mark costs exactly one extra equation in each positive layer. Thus all such plane representatives lift along any deformation of the marks. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}


variable {F : H 3 K} {F' : H 3 L}

variable {u : FamilyMarks x} {v : Ten → K × K}


open EPIShared.ActualAtSitesMatrix

theorem simple_rows (n : ℕ) :
    jetLength (ordersOf (Seam.layer n 1)) = jetLength (ordersOf (Seam.layer n 0)) + 1 := by
  simp [jetLength,ordersOf,Seam.layer,systemClass,Fin.sum_univ_succ,BiranII.tri,add_comm]

theorem simple_full [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) (n : ℕ) :
    Full (site (point e)) (Seam.layer (n+1) 1) := by
  have b := simple_dimension e n
  rw [h0_eq (layer_nonneg ..),sections,system_dimension] at b
  have l := Seam.rows (n+1)
  have m := simple_rows (n+1)
  have z : (Seam.layer (n+1) 0).1 = (Seam.layer (n+1) 1).1 := rfl
  rw [z] at l
  apply BiranII.space_onto _ _ _ (by omega)
  rw [BiranII.planeExact,b]
  omega

theorem lift_simple [CharZero K] [IsAlgClosed K] (t : ChartPair π (point e) x')
    (l : f ∈ sections (site (point e)) (Seam.layer (n+1) 1)) :
    ∃ f' ∈ sections (site x') (Seam.layer (n+1) 1), Coeff π f f' :=
  t.sites.sectionLift (simple_full e n) l

end
end EPI.Incidence.Coble.Deform
