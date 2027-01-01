import EPI.MarkedSliceDual

/-! First-order lifting is precisely the existence of one equation
over the dual numbers through the ten moving fat points. -/
namespace EPI.Incidence.Coble.Transverse
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal Deform Smoothing MarkedSlice
variable {K : Type*} [Field K] {v : Ten → K × K}
  {f : R K} {a : Div} {w : Motion K}

def movingSites (v : Ten → K × K) (w : Motion K) : Ten → D K × D K :=
  fun i => (jet (v i).1 (w i 0), jet (v i).2 (w i 1))

theorem moving_velocity (v : Ten → K × K) (w : Motion K) :
    velocity (movingSites v w) = w := by
  funext i j
  fin_cases j <;> rfl

def deformEquation (f g : R K) : Bin (D K) :=
  MvPolynomial.map (liftK K) f + C (eps (1 : K)) * MvPolynomial.map (liftK K) g

theorem deform_coeff (f g : R K) (d) :
    (deformEquation f g).coeff d = jet (f.coeff d) (g.coeff d) := by
  rw [deformEquation,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C_mul,coeff_map,coeff_map]
  change jet (f.coeff d) 0 + jet (0 : K) 1 * jet (g.coeff d) 0 = _
  rw [jet_mul]
  apply TrivSqZeroExt.ext <;> simp

theorem deform_degree {d : ℕ} {g : R K} (h : f.totalDegree ≤ d) (k : g.totalDegree ≤ d) :
    (deformEquation f g).totalDegree ≤ d := by
  apply Finset.sup_le
  intro j hj
  by_cases r : f.coeff j = 0
  · refine (le_totalDegree (p := g) (s := j) ?_).trans k
    rw [MvPolynomial.mem_support_iff]
    intro e
    apply MvPolynomial.mem_support_iff.mp hj
    rw [deform_coeff,r,e]
    rfl
  · exact (le_totalDegree (MvPolynomial.mem_support_iff.mpr r)).trans h

def PlaneLift (v : Ten → K × K) (a : Div) (f : R K) (w : Motion K) : Prop :=
  ∃ F : Bin (D K), F.totalDegree ≤ a.1.toNat ∧
    MvPolynomial.map (residue K) F = f ∧ Smoothing.tests a (movingSites v w) F = 0

theorem PlaneLift.lift (h : PlaneLift v a f w) : Normal.Lift v a f w := by
  obtain ⟨F,d,r,z⟩ := h
  have b : Realize v a f w 0 := by
    refine ⟨(dual K F).snd,(dual_degree _).trans d,?_⟩
    funext j
    have k := tests_read (movingSites v w) a F j
    rw [z,show reducedSites (movingSites v w) = v from rfl,r,moving_velocity] at k
    exact k.symm
  exact differential_zero.mp (b.obstruct.trans (map_zero _))

theorem plane_lift_iff (h : f ∈ sections v a) : PlaneLift v a f w ↔ Normal.Lift v a f w := by
  refine ⟨PlaneLift.lift,?_⟩
  rintro ⟨g,d,k⟩
  rw [mem_restrictTotalDegree] at d
  have r : MvPolynomial.map (residue K) (deformEquation f g) = f := by
    ext j
    rw [base_coeff,deform_coeff]
    rfl
  have l : (dual K (deformEquation f g)).snd = g := by
    ext j
    rw [(dual_coeff _ j).2,deform_coeff]
    rfl
  have e : changeTest v a f g w = 0 := by
    rw [changeTest,← map_zero (localJets v a),jet_equiv]
    simpa only [Normal.derivative,Pi.zero_apply,sub_zero] using k
  refine ⟨deformEquation f g,deform_degree (mem_sections.mp h).1 d,r,?_⟩
  funext j
  apply TrivSqZeroExt.ext
  · have b := tests_map (residue K) a (movingSites v w) (deformEquation f g)
    rw [r] at b
    exact (congrFun b j).trans (congrFun (tests_zero h) j)
  · rw [tests_read,show reducedSites (movingSites v w) = v from rfl,r,l,moving_velocity,e]
    rfl

end
end EPI.Incidence.Coble.Transverse
