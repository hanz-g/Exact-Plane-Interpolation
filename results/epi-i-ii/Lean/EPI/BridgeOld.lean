import EPI.BridgeDifferences
import EPI.BridgeFrames

/-! The old fast pencil restricted to the normalization. The four contacts from the chosen line complement the eighteen exceptional branches. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q P : Bin K} {F G : Bin (Bin K)}
variable {x : Point K} {e : FieldOfDefinition →+* K} {a b : K}

variable {l : EPI.Incidence.value Marked.system x = 0} {o : Marked.Open x}

open Module

variable {i : Label}

def old (x : Point K) (a b : K) : Bin K :=
  (C a * U x + C b * Image.W x) * Cusp.finite x

theorem u_hom (x : Point K) : (U x).IsHomogeneous 4 := by
  have l := V_degree x 1
  rw [factor_y] at l
  exact homogeneous_quotient (axis_form K) (axis_nonzero K) l

theorem w_hom (x : Point K) : (Image.W x).IsHomogeneous 4 := by
  have l := V_degree x 2
  rw [factor_z] at l
  exact homogeneous_quotient (axis_form K) (axis_nonzero K) l

theorem old_hom (x : Point K) (a b : K) : (old x a b).IsHomogeneous 22 :=
  (((u_hom x).C_mul a).add ((w_hom x).C_mul b)).mul (finite_hom x)

theorem all_labels (i : Label) :
    (∃ j : Fin 4, i = j.castAdd 18) ∨ ∃ j : Pairs, i = Image.label j := by
  revert i
  decide +kernel

theorem finite_vanish (x : Point K) (j : Pairs) :
    atPair (contact x (Image.label j)) 1 (Cusp.finite x) = 0 := by
  rw [← product_linear,map_prod]
  exact prod_eq_zero (mem_univ j) (vanish_self (Cusp.spot x j))

theorem finite_avoid (o : Marked.Open x) (i : Fin 4) :
    atPair (contact x (i.castAdd 18)) 1 (Cusp.finite x) ≠ 0 := by
  rw [← product_linear,map_prod]
  apply prod_ne_zero_iff.mpr
  intro j _
  have d : ∀ i : Fin 4, ∀ j : Pairs, i.castAdd 18 ≠ Image.label j := by decide +kernel
  change eval ![_,_] (vanishAt (Cusp.spot x j)) ≠ _
  rw [vanishing]
  simpa [wedge,Cusp.spot,branch,sub_eq_zero,o.distinct.eq_iff] using d i j

end
end EPI.Incidence.Coble.Bridge
