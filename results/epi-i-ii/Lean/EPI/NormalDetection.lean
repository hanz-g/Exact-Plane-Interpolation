import EPI.NormalResponse

/-! Every nonzero quartic on the normalization detects a first-order variation supported at one of three finite nodes. No determinant or generic choice is involved. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

open Module
variable {e : FieldOfDefinition →+* K} {d m n : ℕ} {a : Div}

variable {i : Fin 9} {j : Ten} {b : Branch} {Q U : H 2 K}

theorem detected_at [CharZero K] (e : FieldOfDefinition →+* K) (l : ordered j = some i)
    (a : f ∈ sections (site (point e)) Cusp.quartic)
    (r : residualRelation (point e) 4 2 1 f Q)
    (y : eval (branch (point e) (some i,true)) Q ≠ 0) :
    ∃ u ∈ moving (site (point e)), ¬Fill (site (point e)) decic (scale f u) := by
  obtain ⟨F,h,rfl,p⟩ := r
  obtain ⟨G,z,s,w,t⟩ := asymmetry e l
  refine ⟨_,isolate_mem s,fun b => ?_⟩
  obtain ⟨H,o,k,m⟩ := decic_contact e l h z b
  obtain ⟨d,n⟩ := (quartic_simple e p y).exact_two t
  have g : j ≠ 0 := fun c => by subst j;change none = some i at l;contradiction
  have v : ell (point e) (some i,false)^1 ∣ pull (point e) F := by
    rw [← l]
    exact branch_order h (other_order (d:=4) (m:=2) (n:=1) a g) (origin_divides e j false)
  have t' := mul_dvd_mul v w
  rw [← pow_add,show (1:ℕ)+2 = 3 from rfl] at t'
  have u := dvd_add (m false) t'
  have q := dvd_add ((pow_dvd_pow _ (show 2 ≤ 3 by decide)).trans (m true)) d
  rw [sub_add_cancel] at u q
  have e' := excessive o l e k u q
  have r := m true
  rw [e',zero_sub] at r
  exact n (dvd_neg.mp r)

def tripleBranch (x : Point K) (i : Fin 3) := branch x (some (i.castLE (by decide : 3 ≤ 9)),true)

theorem separate_three (o : Marked.Open x) : Separate (tripleBranch x) where
  ne i := branch_ne _ _
  distinct i j t := (branch_sep o).distinct _ _ (by simpa using t)

theorem detect [CharZero K] (e : FieldOfDefinition →+* K)
    (a : f ∈ sections (site (point e)) Cusp.quartic) (b : f ≠ 0) :
    ∃ u ∈ moving (site (point e)), ¬Fill (site (point e)) decic (scale f u) := by
  obtain ⟨B,t⟩ := quartic_equiv e
  let q := B ⟨f,a⟩
  have h : q.val ≠ 0 := fun r =>
    b (congrArg Subtype.val (B.injective ((show B ⟨f,a⟩ = 0 from Subtype.ext r).trans
      (map_zero B).symm)))
  obtain ⟨i,l⟩ := not_forall.mp (mt ((separate_three (opens e)).determine
    (by decide : 2+1 = Fintype.card (Fin 3)) q.property) h)
  obtain ⟨j,d⟩ := reordered.surjective (some (i.castLE (by decide : 3 ≤ 9)))
  exact detected_at e d a (t ⟨f,a⟩) l

end
end EPI.Incidence.Coble.Normal
