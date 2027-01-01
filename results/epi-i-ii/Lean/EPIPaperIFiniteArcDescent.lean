import EPIPaperITwoConsecutiveKernels
import EPIPaperILinkedSpecialization

/-! Simultaneous descent on an approximate lift. There is no
requirement of a lift through the next infinitesimal order. -/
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
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals

theorem approximate_test {w' : ℕ} (z : approxSpace D b w) (le : w' ≤ w) :
    truncated D b w' (planeColumn K D z.val) :=
  ⟨z.val,rfl,approx_mono le z.property⟩

theorem finite_force (hx : fibre K x ≠ 0) (hy : fibre K y ≠ 0)
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (F : symbols D b x y q p a c (q*a-1) = ⊥)
    (S : symbols D b y x p q c a (p*c-1) = ⊥)
    (wf : q*a ≤ w) (ws : p*c ≤ w) (z : approxSpace D b w) :
    ∃ r : R K, fibre K (planeColumn K D z.val) = (fibre K x)^a * (fibre K y)^c * r ∧
      res (fibre K x) r ∈ topImages D b x y p a c hq ∧
      res (fibre K y) r ∈ topImages D b y x q c a hp := by
  let C : Crossing (coeffRing K) (R K) := ⟨fibre K,x,y,tau K,parameter K,hx,hy,cop⟩
  let U : ∀ _ : Unit, approxSpace D b w → coeffRing K := fun _ g => planeColumn K D g.val
  have f : predecessorZero (fun _ : Unit => C) U q p a c := by
    intro l m _
    have h := symbols_zero.mp F _ (approximate_test l (by omega)) (m ())
    rw [Nat.sub_add_cancel (Nat.mul_pos hq ha)] at h
    exact h
  have s : predecessorZero (fun _ : Unit => C.rev) U p q c a := by
    intro l m _
    have h := symbols_zero.mp S _ (approximate_test l (by omega)) (m ())
    rw [Nat.sub_add_cancel (Nat.mul_pos hp hc)] at h
    exact h
  have step (l : approxSpace D b w) (i : Unit) :
      U i ((PowerSeries.X : PowerSeries K) • l) = C.t * U i l := by
    have h := column_power l.val 1
    rw [pow_one,pow_one] at h
    exact h
  obtain ⟨u,v⟩ := saturate (fun _ : Unit => C) U
    (fun l => (PowerSeries.X : PowerSeries K) • l) step hq hp ha hc f s z ()
  obtain ⟨r,t,l,h,e,_⟩ := C.top hq hp ha hc u v
  have hg : fibre K (planeColumn K D z.val) = fibre K x ^ a * fibre K y ^ c * fibre K l := by
    change planeColumn K D z.val = x^a*y^c*l + tau K*h at e
    rw [e,map_add,map_mul,map_mul,map_pow,map_pow,map_mul,(parameter K).vanish,zero_mul,add_zero]
  refine ⟨fibre K l,hg,top_mem hq (approximate_test z wf) r hg,
    top_mem hp (approximate_test z ws) t ?_⟩
  rw [hg,mul_comm ((fibre K x)^a)]

end
end EPI.Incidence.Coble.TwoWeights
