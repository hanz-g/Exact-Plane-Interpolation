import EPI.NearResidual

/-! Raise the residual center only while a row vanishes identically.
The process stops with a valid length formula and an ordinary order u. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine
variable {K : Type*} [Field K] {a b c d x : K × K} {f g l : R K} {n m j : ℕ}

variable (o : Cluster K)
variable (p : K × K) (w : Orders)
variable (v : Orders)

theorem unload (h : near w ≤ w.l + 1) (i : ℕ) (b : i ≤ w.l) :
    ∃ u ≤ i, colength (node o p (rest w v i)) = charges (rest w v u) := by
  induction i with
  | zero =>
    refine ⟨0,le_rfl,length_formula o p _ ?_⟩
    simp only [near,rest] at h ⊢
    omega
  | succ i ih =>
    rcases le_or_gt (near (rest w v (i+1))) ((rest w v (i+1)).l+1) with t|t
    · exact ⟨_,le_refl _,length_formula o p _ t⟩
    obtain ⟨u,y,z⟩ := ih (by omega)
    rw [forced o p _ (by omega : (rest w v (i+1)).l < _),step w v i b]
    exact ⟨u,Nat.le_succ_of_le y,z⟩

theorem trace_number (h : Values o p v f) (a : near w ≤ w.l+1) :
    ∃ u ≤ v.l, colength (traceIdeal (node o p w) f) + charges (rest w v u) = charges w := by
  have y := trace_length (node o p w) f
  obtain ⟨u,i,t⟩ := unload o p w v a (min w.l v.l) (min_le_left ..)
  rw [length_formula o p w a,residual_eq o p w v h,t] at y
  exact ⟨u,i.trans (min_le_right ..),y⟩

theorem trace_at (h : Values o p v f) (a : near w ≤ w.l+1) (i : ℕ)
    (m : ∀ u ≤ v.l, charges (rest w v i) ≤ charges (rest w v u)) :
    colength (traceIdeal (node o p w) f) + charges (rest w v i) ≤ charges w := by
  obtain ⟨u,e,l⟩ := trace_number o p w v h a
  exact (Nat.add_le_add_left (m u e) _).trans_eq l

end
end EPI.Adjoint.Near
