import EPI.QuartetSymmetric

/-! Degrees of the binary factors and the extra insertion row at odd centers. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading
namespace Diagram
variable (v : Diagram)

theorem G_homogeneous (a b c d : K × K) (j : ℕ) :
    (v.G a b c d j).IsHomogeneous (v.fixedDegree j) := by
  have hu (f : R K) (s : ℕ) : (top 1 f ^ s).IsHomogeneous s := by
    simpa only [one_mul] using (homogeneousComponent_isHomogeneous 1 f).pow s
  rw [G,fixedDegree,add_assoc]
  exact (hu _ _).mul ((hu _ _).mul (hu _ _))

theorem G_degree (h : General a b c d) (j : ℕ) :
    (v.G a b c d j).totalDegree = v.fixedDegree j :=
  (v.G_homogeneous a b c d j).totalDegree (v.G_ne h j)

theorem higher (h : General a b c d) {j : ℕ} (hj : 1 ≤ j) :
    symbol v.w (sites a b c d) (v.l+j) =
    multiple (v.G a b c d j) (forms K (v.l+j-(v.G a b c d j).totalDegree)) := by
  rw [v.higher_symbol h hj,v.G_degree h]

def D (a b c d : K × K) : R K :=
  top 1 (eqn a b) * (top 1 (eqn a c) * top 1 (v.edge a b c d))

def insertRow (a b c d : K × K) : Submodule K (R K) :=
  multiple (v.G a b c d 0 * v.D a b c d) (forms K (v.core.h-4))

theorem D_homogeneous (a b c d : K × K) : (v.D a b c d).IsHomogeneous 3 :=
  (homogeneousComponent_isHomogeneous 1 _).mul
    ((homogeneousComponent_isHomogeneous 1 _).mul (homogeneousComponent_isHomogeneous 1 _))

theorem D_ne (h : General a b c d) : v.D a b c d ≠ 0 := by
  have nz {f : R K} (e : f.totalDegree = 1) : top 1 f ≠ 0 := by
    rw [Ne,vanish e.le]
    rintro (rfl|t)
    · simp at e
    · omega
  exact mul_ne_zero (nz (PlaneLine.degree h.abc)) (mul_ne_zero
    (nz (PlaneLine.degree h.ac.abc)) (nz (v.edge_degree h)))

theorem insert_rank (h : General a b c d) (hl : 4 ≤ v.core.h) :
    finrank K (v.insertRow a b c d) = v.core.h-3 := by
  rw [insertRow,multiple_rank (mul_ne_zero (v.G_ne h 0) (v.D_ne h)),forms_rank]
  omega

theorem insert_le (a b c d : K × K) (hl : 4 ≤ v.core.h) :
    v.insertRow a b c d ≤ forms K (v.l-1) := by
  intro f hf
  obtain ⟨g,hg,rfl⟩ := (mem_multiple ..).mp hf
  have e : g.IsHomogeneous (v.core.h-4) := hg
  have u := ((v.G_homogeneous a b c d 0).mul (v.D_homogeneous a b c d)).mul e
  rw [show v.fixedDegree 0 + 3 + (v.core.h-4) = v.l-1 from by unfold fixedDegree l;omega] at u
  exact u

theorem odd_restriction (h : General a b c d) (ho : v.core.even = false) :
    finrank K (symbol v.w (sites a b c d) v.l) = v.core.h+1 := by
  rw [v.odd_symbol h ho,multiple_rank (v.G_ne h 0),forms_rank]

theorem even_restriction (h : General a b c d) (he : v.core.even = true) :
    finrank K (symbol v.w (sites a b c d) v.l) = v.core.b+1 := by
  rw [v.even_symbol h he,multiple_rank (v.G_ne h 0),pencil_rank h]

end Diagram

end
end EPI.Quartet
