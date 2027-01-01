import EPI.VaryGradient

/-! Recover divisibility by the eighteen finite branches from the nine old point conditions on the unpaired family. -/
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


theorem FamilyMarks.parallel (t : FamilyMarks x) (j : Ten) (b : Bool) :
    Parallel (Image.atPair x (branch x (ordered j,b))) (pointOn x j) := by
  rw [actual_node]
  cases b
  · exact fun _ _ => mul_comm _ _
  exact (Parallel.of_scale (paired t.openChart t.samePoints (ordered j))).symm

theorem FamilyMarks.divisor (t : FamilyMarks x) (j : Ten) (b : Bool) (i : Fin 2) :
    vanishAt (branch x (ordered j,b)) ∣ pull x (originAt (site x j) i) := by
  let w := branch x (ordered j,b)
  have z := t.parallel j b
  have r : eval w (pull x (originAt (site x j) i)) = 0 := by
    rw [pull_at,originAt,map_sub,map_mul,eval_X,eval_X,eval_C,slope_site,sub_eq_zero,
      div_mul_eq_mul_div,eq_div_iff (t.charts j)]
    exact (z i.succ 0).trans (mul_comm _ _)
  have u := pull_hom x (origin_hom (site x j) i)
  obtain ⟨a,_,s⟩ := Torsion.point_factor (d:=5) (branch_ne _ _) u r
  exact ⟨a,s.symm⟩

theorem FamilyMarks.finite_order (t : FamilyMarks x) (i : Pairs) (h : F.IsHomogeneous d)
    (l : affine F ∈ sections (site x) (systemClass d m n)) :
    Cusp.linear x i ^ n ∣ pull x F := by
  obtain ⟨j,k⟩ := reordered.surjective (some i.1)
  have a : j ≠ 0 := fun z => by subst j;change none = some i.1 at k;contradiction
  apply branch_order h (other_order l a)
  intro r
  rw [Cusp.linear,Cusp.spot,← k]
  exact t.divisor j _ _

theorem FamilyMarks.divide (t : FamilyMarks x) (h : F.IsHomogeneous d)
    (l : affine F ∈ sections (site x) (systemClass d m n))
    (b : pull x F = axis K ^ m * p) : finite x ^ n ∣ p := by
  rw [← product_linear]
  apply collect t.openChart
  intro i
  exact (Cusp.prime x i).pow_dvd_of_dvd_mul_left n (avoid_axes t.openChart _ m)
    (by rw [← b];exact t.finite_order i h l)

end
end EPI.Incidence.Coble.Deform
