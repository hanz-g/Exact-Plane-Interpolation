import EPI.QuartetFactors

/-! Section 7. Explicit binary factors and the pointwise inclusion into the proposed local symbol. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading
namespace Diagram
variable (v : Diagram)

def G (a b c d : K × K) (j : ℕ) : R K :=
  top 1 (eqn a b) ^ (v.p-j) * (top 1 (eqn a c) ^ (v.q-j) * top 1 (v.edge a b c d) ^ (v.r-j))

def tailSpace (a b c d : K × K) (j : ℕ) : Submodule K (R K) :=
  if j = 0 ∧ v.core.even then pencil a b c d v.core.b else forms K (v.rest j)

def part (a b c d : K × K) (j : ℕ) := multiple (v.G a b c d j) (v.tailSpace a b c d j)

def target (a b c d : K × K) (k : ℕ) : Submodule K (R K) :=
  if k < v.l then ⊥ else v.part a b c d (k-v.l)

theorem target_add (a b c d : K × K) (j : ℕ) :
    v.target a b c d (v.l+j) = v.part a b c d j := by
  simp [target]

theorem edge_degree (h : General a b c d) : (v.edge a b c d).totalDegree = 1 := by
  unfold edge
  split
  · exact PlaneLine.degree h.ad.abc
  · exact PlaneLine.degree h.bc.abc

theorem G_ne (h : General a b c d) (j : ℕ) : v.G a b c d j ≠ 0 := by
  have nz {f : R K} (e : f.totalDegree = 1) : top 1 f ≠ 0 := by
    rw [Ne,vanish e.le]
    rintro (rfl|t)
    · simp at e
    · omega
  exact mul_ne_zero (pow_ne_zero _ (nz (PlaneLine.degree h.abc)))
    (mul_ne_zero (pow_ne_zero _ (nz (PlaneLine.degree h.ac.abc)))
      (pow_ne_zero _ (nz (v.edge_degree h))))

theorem power {u : R K} (h : u.totalDegree ≤ 1) (r : ℕ) : (u^r).totalDegree ≤ r :=
  (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ h).trans_eq (mul_one r))

theorem component (h : General a b c d) (j : ℕ) (bnd : g.totalDegree ≤ v.rest j) :
    top (v.l+j) (eqn a b ^ (v.p-j) * (eqn a c ^ (v.q-j) * (v.edge a b c d ^ (v.r-j) * g))) =
      v.G a b c d j * top (v.rest j) g := by
  have pow {u : R K} (hu : u.totalDegree ≤ 1) (r : ℕ) : top r (u^r) = top 1 u ^ r := by
    simpa only [one_mul] using top_pow hu r
  have hr := power (v.edge_degree h).le (v.r-j)
  have hq := power (degree_le a c) (v.q-j)
  have hp := power (degree_le a b) (v.p-j)
  have hrg := (totalDegree_mul ..).trans (Nat.add_le_add hr bnd)
  have hqg := (totalDegree_mul ..).trans (Nat.add_le_add hq hrg)
  rw [v.split_degree,top_mul hp hqg,top_mul hq hrg,top_mul hr bnd,pow (degree_le a b),
    pow (degree_le a c),pow (v.edge_degree h).le,G,mul_assoc,mul_assoc]

theorem rest_zero : v.rest 0 = v.core.h := by
  unfold rest fixedDegree l
  omega

theorem tail_mem (h : General a b c d) (j : ℕ) (bnd : g.totalDegree ≤ v.rest j)
    (ug : v.residual a b c d j g) :
    top (v.rest j) g ∈ v.tailSpace a b c d j := by
  unfold tailSpace
  split
  next e =>
    obtain ⟨rfl,even⟩ := e
    have bh : v.rest 0 = 2*v.core.b := by
      rw [rest_zero]
      generalize v.core = u at even ⊢
      cases u <;> simp [Core.even,Core.h] at even ⊢
    have fit : Fits a b c d v.core.b g := by
      rw [residual_zero] at ug
      generalize v.core = u at *
      cases u <;> simp [Core.even,Core.first,Core.last] at even ug ⊢ <;> exact ug.fits
    rw [bh,← leading h,mem_symbol]
    exact ⟨g,bh ▸ bnd,fits_iff.mp fit,rfl⟩
  · exact homogeneousComponent_mem _ _

theorem inclusion (h : General a b c d) (k : ℕ) :
    symbol v.w (sites a b c d) k ≤ v.target a b c d k := by
  by_cases hk : k < v.l
  · have ht := v.parity
    have hm : 2*k < v.x+v.y+v.z+v.t := by split at ht <;> omega
    rw [w,no_lower h hm]
    exact bot_le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
  rw [target_add]
  intro f hf
  obtain ⟨g,bnd,u,rfl⟩ := (mem_symbol ..).mp hf
  by_cases nz : g = 0
  · rw [nz,map_zero]
    exact zero_mem _
  obtain ⟨z,e,hd,uz⟩ := v.divide h j (marks_iff.mpr u) nz bnd
  exact ⟨_,v.tail_mem h j hd uz,by rw [e,v.component h j hd];rfl⟩

end Diagram

end
end EPI.Quartet
