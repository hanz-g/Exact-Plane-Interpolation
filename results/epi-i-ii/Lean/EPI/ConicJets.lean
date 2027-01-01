import EPI.ConicRestore

/-! Match the normalized residual inputs with the original Hasse jet
coordinates, retaining the units of the output factors. -/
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

theorem lbound (o : Cluster K) : count o ≤ o.v.core.h+1 := by
  have h := o.v.core.half
  unfold count
  omega

def firstJet (s : K) (f : o.H) (i : Fin (count o)) :=
  shift s _ (coordinates K _ f) (i.castLE (lbound o))

theorem same_jet {e n m : ℕ} (h : degree e m = n) {l : m ≤ n+1}
    (s : K) (f : forms K n) :
    ∃ g : forms K (degree e m), g.val = f.val ∧
      initialJet (m:=m) (e:=e) s g =
        (fun i : Fin m => shift s _ (coordinates K _ f) (i.castLE l)) := by
  subst n
  exact ⟨f,rfl,rfl⟩

namespace Model
variable (w : Model o s)

theorem initial (f : o.H) :
    ∃ g : forms K (degree w.e (count o)), g.val = f.val ∧
      initialJet (m:=count o) (e:=w.e) s g = firstJet (o:=o) s f :=
  same_jet w.deg (l:=lbound o) s f

theorem polar [Infinite K] :
    ∃ y : Fin (count o) → K → R K, (∀ i, Family (y i)) ∧
      (∀ i, y i 0 = ((w.seed.unit 0)⁻¹)^(count o-i.val) • w.seed.limit (count o) i.val) ∧
      ∀ f : o.H, ∃ r : K → R K, Family r ∧
        ∀ᶠ t in cofinite, ∃ g : R K, g ∈ system o.v.w (w.motion t).points o.v.l ∧
          top o.v.l g = o.fixed*f.val ∧ top (o.v.l-1) g =
            o.fixed*termsAt (count o) y (firstJet (o:=o) s f) t + r t := by
  obtain ⟨y,h,b,a⟩ := w.seed.expansion w.X_eq w.Y_eq (count o)
  refine ⟨y,h,b,fun f => ?_⟩
  obtain ⟨g,q,l⟩ := w.initial f
  obtain ⟨z,r,u⟩ := a g
  refine ⟨_,((Family.fixed o.fixed).mul r).add (Family.fixed (w.adjust f.val)),?_⟩
  filter_upwards [u,w.restored] with t k e
  rw [q,l] at k
  obtain ⟨G,u,v,b⟩ := e _ _ k
  refine ⟨G,u,v,?_⟩
  rw [b,mul_add,add_assoc]

end Model

end
end EPI.Quartet.Conic
