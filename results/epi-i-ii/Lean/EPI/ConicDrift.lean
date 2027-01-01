import EPI.ConicJets
import EPI.QuartetVariation

/-! Apply the negative-lift formula on the original graded row space,
including the transport from any moving representative. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

variable {x y z : K}

variable {s : K} {j : ℕ}

variable {v : Diagram}

variable {o : Cluster K} {e : ℕ}

open EPI.Collision LinearMap
variable {W : Type*} [AddCommGroup W] [Module K W]
  (F : ∀ j, W →ₗ[K] Layer K j) (r : Cluster.Motion o)

def residue (o : Cluster K) (j : ℕ) : R K →ₗ[K] Row o.jets j :=
  (symbolKernel o.jets j).mkQ.comp (layerCoeff K j)

theorem residue_top (j : ℕ) (f : R K) :
    residue o j (top j f) = residue o j f := by
  rw [residue,comp_apply,comp_apply,layerCoeff_top]

theorem drift_value (x : W) (j : Fin o.v.cutoff)
    (u : f ∈ system o.v.w r.points (j.val+1))
    (v : top (j.val+1) f = form K (j.val+1) (F (j.val+1) x)) :
    r.drift F x j = -residue o j.val f := by
  change Submodule.quotEquivOfEq _ _ (r.symbol_eq j.val)
    ((EPI.Collision.split r.jets).reduced F o.v.cutoff 1 x j) = _
  rw [Split.derivative]
  have g := negative_term o.v.w r.points (EPI.Collision.split r.jets) (F (j.val+1) x) u v
  change (EPI.Collision.split r.jets).row j.val (r.jets (j.val+1) (F (j.val+1) x)) =
    -(symbolKernel r.jets j.val).mkQ (layerCoeff K j.val f) at g
  rw [g,map_neg,Submodule.mkQ_apply,Submodule.quotEquivOfEq_mk]
  rfl

theorem drift_zero (x : W) (j : Fin o.v.cutoff)
    (v : form K (j.val+1) (F (j.val+1) x) = 0) :
    r.drift F x j = 0 := by
  rw [drift_value F r x j (f:=0) (zero_mem _) (by rw [map_zero,v]),map_zero,neg_zero]

namespace Model
variable (w : Model o s)

theorem critical_value {r' : K} (x : W)
    (u : f ∈ system o.v.w (w.motion r').points o.v.l)
    (v : top o.v.l f = form K o.v.l (F o.v.l x)) :
    (w.motion r').drift F x o.label = -residue o (o.v.l-1) (top (o.v.l-1) f) := by
  have h : o.label.val+1 = o.v.l := Nat.sub_add_cancel w.l_pos
  rw [residue_top]
  exact drift_value F _ x o.label (h.symm ▸ u) (by rw [h];exact v)

end Model

end
end EPI.Quartet.Conic
