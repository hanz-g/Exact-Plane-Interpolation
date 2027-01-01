import EPIPaperIWeightChartCongruence
import EPIPaperIGluedProfileKernel

/-! A lift of the Čech transitions to equations on the total space.
The overlap is written in the target frame. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
universe u v w

variable {K : Type u} [Field K]
namespace FlagAtlas
variable (C : FlagAtlas K) {q p a b w : ℕ}

structure Total (q : ℕ) where
  X : ∀ i, WeightChart (C.A i)
  Y : ∀ e, WeightChart (C.B e)
  src : ∀ e, (X (C.fromChart e)).Over (Y e) (C.src e).toRingHom q
  dst : ∀ e, (X (C.toChart e)).Over (Y e) (C.dst e).toRingHom q
  c : ∀ e, (Y e).red (src e).u = (C.c e : C.B e)
  z : ∀ e, (Y e).red (src e).z = C.z e
  unit : ∀ e, (Y e).red (dst e).u = 1
  zero : ∀ e, (Y e).red (dst e).z = 0
  D : ∀ e, (Y e).total
  factor : ∀ e, (C.line e : C.B e) * (Y e).red (D e) = 1

namespace Total
variable {C} (L : C.Total q)

def coherent (f : ∀ i, (L.X i).total) (w : ℕ) : Prop :=
  ∀ e, (L.src e).φ (f (C.fromChart e)) - L.D e * (L.dst e).φ (f (C.toChart e)) ∈
    initialWeightIdeal (L.Y e).x (L.Y e).t q (w+1)

theorem consistent (hq : 0 < q) {f : ∀ i, (L.X i).total} (co : L.coherent f w)
    (h : ∀ i, f i ∈ initialWeightIdeal (L.X i).x (L.X i).t q w) (e : C.edge) :
    C.consistent (fun i => (L.X i).read hq (h i)) e := by
  have ht := initialWeightIdeal_le_of_coordinate_change q w (L.dst e).eq
    (map_weight (L.dst e).φ (L.dst e).base (h (C.toChart e)))
  funext j
  have r := WeightChart.transition_mod (L.src e) hq (co e) (h _) ht j
  have t := WeightChart.transition (L.dst e) hq (one_mul _).symm (h _) ht j
  rw [map_one, one_mul, L.unit, L.zero, shift_id] at t
  rw [t, L.c, L.z] at r
  have m := congrArg ((C.line e : C.B e) * ·) r
  rw [← mul_assoc, L.factor, one_mul] at m
  exact m

end Total

end FlagAtlas
end
end EPI.Incidence.Coble.TwoWeights
