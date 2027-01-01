import EPIPaperIPlaneArcParameter

/-! I, Lemma 3.1. A one-sided test on finite jets of the moving
polynomial space. The order-w symbol only needs rows modulo t^(w+1).
No divisibility by the other weighted ideal is imposed in this test. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}

open EPIPaperI.ActualInitialWeightIdeals

def truncated (D : Div) (b : Ten → PowerSeries K × PowerSeries K)
    (w : ℕ) (g : coeffRing K) : Prop :=
  ∃ z : CoeffCol D → PowerSeries K, Seam.unpack z = g ∧
    ∀ i, PowerSeries.X^(w+1) ∣ jetRows D b z i

theorem truncated_of_lift (z : Lifts D b) (w : ℕ) : truncated D b w (value z) := by
  refine ⟨z.val,rfl,fun i => ?_⟩
  rw [LinearMap.mem_ker.mp z.property]
  exact dvd_zero _

def symbolMap (x : coeffRing K) (q w : ℕ) :=
  ((initialWeightIdeal x (tau K) q (w+1)).restrictScalars K).mkQ

def symbols (D : Div) (b : Ten → PowerSeries K × PowerSeries K)
    (x y : coeffRing K) (q p a c w : ℕ) :=
  Submodule.span K {u | ∃ g : coeffRing K, truncated D b w g ∧
    g ∈ allowed x y (tau K) q p a c w ∧ symbolMap x q w g = u}

theorem symbols_zero :
    symbols D b x y q p a c w = ⊥ ↔
    ∀ g, truncated D b w g → g ∈ allowed x y (tau K) q p a c w →
      g ∈ initialWeightIdeal x (tau K) q (w+1) := by
  rw [symbols,eq_bot_iff,Submodule.span_le]
  constructor
  · intro h g l e
    have r : symbolMap x q w g ∈ (⊥ : Submodule K _) := h ⟨g,l,e,rfl⟩
    rw [Submodule.mem_bot,symbolMap,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at r
    exact r
  · rintro h _ ⟨g,l,e,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_bot,symbolMap,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact h g l e

theorem force (hx : fibre K x ≠ 0) (hy : fibre K y ≠ 0)
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (F : symbols D b x y q p a c (q*a-1) = ⊥)
    (S : symbols D b y x p q c a (p*c-1) = ⊥) (z : Lifts D b) :
    value z ∈ allowed x y (tau K) q p a c (q*a) ∧
    value z ∈ allowed y x (tau K) p q c a (p*c) ∧
    ∃ r : R K, fibre K (value z) = (fibre K x)^a * (fibre K y)^c * r := by
  let C : Crossing (coeffRing K) (R K) := ⟨fibre K,x,y,tau K,parameter K,hx,hy,cop⟩
  let U : ∀ _ : Unit, Lifts D b → coeffRing K := fun _ => value
  have f : predecessorZero (fun _ : Unit => C) U q p a c := by
    intro l m _
    have h := symbols_zero.mp F _ (truncated_of_lift l _) (m ())
    rw [Nat.sub_add_cancel (Nat.mul_pos hq ha)] at h
    exact h
  have s : predecessorZero (fun _ : Unit => C.rev) U p q c a := by
    intro l m _
    have h := symbols_zero.mp S _ (truncated_of_lift l _) (m ())
    rw [Nat.sub_add_cancel (Nat.mul_pos hp hc)] at h
    exact h
  obtain ⟨u,v⟩ := saturate (fun _ : Unit => C) U
    (fun l => (PowerSeries.X : PowerSeries K) • l) (fun l _ => value_step l) hq hp ha hc f s z ()
  obtain ⟨r,t,l,h,e,_⟩ := C.top hq hp ha hc u v
  refine ⟨r,t,fibre K l,?_⟩
  change value z = x^a*y^c*l + tau K*h at e
  rw [e,map_add,map_mul,map_mul,map_pow,map_pow,map_mul,(parameter K).vanish,zero_mul,add_zero]

end
end EPI.Incidence.Coble.TwoWeights
