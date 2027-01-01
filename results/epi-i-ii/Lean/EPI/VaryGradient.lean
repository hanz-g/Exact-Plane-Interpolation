import EPI.VaryImage
import EPI.VaryOpen

/-! On the unpaired open chart, Euler's identity and the two transverse branch velocities annihilate the full gradient at every mark. -/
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

structure FamilyMarks (x : Point K) : Prop where
  openChart : Marked.Open x
  samePoints : Unpaired x
  charts : ∀ i, pointOn x i 0 ≠ 0


theorem family (t : ChartPair π (point e) x') (h : Unpaired x') : FamilyMarks x' :=
  ⟨t.opens (opens e),h,t.charts⟩

theorem FamilyMarks.slope (t : FamilyMarks x) (a : Equation x F) (i : Node) (b : Bool) :
    Image.diff (mark x i) F (velocity x (i,b)) = 0 := by
  have h : Image.diff (Image.atPair x (branch x (i,b))) F (velocity x (i,b)) = 0 := by
    rw [velocity,← Image.follows,a.vanishes]
    simp [Image.diff]
  cases b
  · exact h
  rw [mark,paired t.openChart t.samePoints,diff_scale _ _ _ a.degree,h,mul_zero]

theorem FamilyMarks.partials (t : FamilyMarks x) (a : Equation x F) (i : Node) :
    ∀ j, eval (mark x i) (pderiv j F) = 0 := by
  let M := Matrix.of (![mark x i,velocity x (i,false),velocity x (i,true)] :
    Fin 3 → Fin 3 → K)
  let g : Fin 3 → K := fun j => eval (mark x i) (pderiv j F)
  have h : IsUnit M := M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (branch_det t.openChart i))
  suffices g = 0 from fun j => congrFun this j
  apply Matrix.mulVec_injective_of_isUnit h
  rw [Matrix.mulVec_zero]
  funext j
  fin_cases j
  · change Image.diff (mark x i) F (mark x i) = 0
    rw [diff_euler a.degree,mark_zero a,mul_zero]
  · exact t.slope a i false
  exact t.slope a i true

theorem FamilyMarks.homogeneous (t : FamilyMarks x) (i : Ten) :
    planePoint (site x i) = (pointOn x i 0)⁻¹ • mark x (ordered i) := by
  rw [← actual_node]
  funext j
  fin_cases j <;> simp [site,planePoint,div_eq_mul_inv,t.charts] <;> exact mul_comm _ _

theorem FamilyMarks.sextic (t : FamilyMarks x) (a : Equation x F) :
    affine F ∈ sections (site x) J := by
  rw [mem_sections]
  refine ⟨affine_degree a.degree,fun i => ?_⟩
  change affine F ∈ markedIdeal _ ^ 2
  rw [proj_two a.degree,t.homogeneous,a.degree.eval_smul,mark_zero a,mul_zero]
  exact ⟨rfl,fun j => by rw [a.degree.pderiv.eval_smul,t.partials a,mul_zero]⟩

end
end EPI.Incidence.Coble.Deform
