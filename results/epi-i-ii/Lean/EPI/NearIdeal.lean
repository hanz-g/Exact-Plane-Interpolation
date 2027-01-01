import EPI.NearSeparate

/-! The translated ideal at a marked center with three near points. It is
the intersection of four multiplicative filtrations, even for incompatible orders. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine
variable {K : Type*} [Field K] {a b c d x : K × K} {f g l : R K} {n m j : ℕ}

variable (o : Cluster K)
variable (p : K × K) (w : Orders)

def condition (p : K × K) (l : R K) (n : ℕ) : Ideal (R K) where
  carrier := {f | Weight l n (shift p f)}
  zero_mem' := by change Weight l n (shift p 0);rw [map_zero];exact weight_zero _ _
  add_mem' := by
    intro f g a b
    change Weight l n (shift p (f+g))
    rw [map_add]
    exact Weight.add a b
  smul_mem' := by
    intro f g a
    change Weight l n (shift p (f*g))
    rw [map_mul,mul_comm]
    exact Weight.mul (m:=0) a (low _ _)

def node : Ideal (R K) := condition p 0 w.l ⊓
  (condition p (A o) (w.l+w.p) ⊓
    (condition p (B o) (w.l+w.q) ⊓ condition p (D o) (w.l+w.r)))

theorem mem_node (f : R K) :
    f ∈ node o p w ↔ Weight 0 w.l (shift p f) ∧
      Weight (A o) (w.l+w.p) (shift p f) ∧ Weight (B o) (w.l+w.q) (shift p f) ∧
      Weight (D o) (w.l+w.r) (shift p f) := Iff.rfl

theorem support : AtPoint p (node o p w) := by
  refine ⟨w.cutoff,fun f h => ?_⟩
  have t := (ordinary ..).mpr h
  simp only [Orders.cutoff] at t
  exact (mem_node ..).mpr ⟨t.mono (by omega),(t.higher _).mono (by omega),
    (t.higher _).mono (by omega),(t.higher _).mono (by omega)⟩

instance node_finite : Module.Finite K (R K ⧸ node o p w) := (support o p w).finite

theorem node_iff (f : R K) : f ∈ node o p w ↔ withOrders o p w f := by
  rw [mem_node,ordinary,withOrders]
  refine and_congr_right fun a => ?_
  constructor
  · rintro ⟨b,c,d⟩ j h _
    exact (separate o w h).mpr ⟨b j,c j,d j⟩
  intro h
  have row (j : ℕ) : A o^(w.l+w.p-j) ∣ top j (shift p f) ∧
      B o^(w.l+w.q-j) ∣ top j (shift p f) ∧ D o^(w.l+w.r-j) ∣ top j (shift p f) := by
    by_cases t : j < w.l
    · rw [EPI.Endpoint.top_suppressed p a t]
      exact ⟨dvd_zero _,dvd_zero _,dvd_zero _⟩
    by_cases v : j < w.cutoff
    · exact (separate o w (by omega)).mp (h _ (by omega) v)
    simp only [Orders.cutoff] at v
    rw [show w.l+w.p-j=0 by omega,show w.l+w.q-j=0 by omega,show w.l+w.r-j=0 by omega]
    simp
  exact ⟨fun j => (row j).1,fun j => (row j).2.1,fun j => (row j).2.2⟩

end
end EPI.Adjoint.Near
