import EPI.ConicCases

/-! The entire affine product divided out of a lift is fixed along the
motion up to a scalar. Normalize it to have exactly the original top form. -/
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

def pinned (v : Diagram) (s x y z r : K) (j : ℕ) :=
  pack v j (fixedEdge s x 0) (fixedEdge s y 0) (fixedEdge s z r)

theorem pinned_bound (v : Diagram) (s x y z r : K) (j : ℕ) :
    (pinned v s x y z r j).totalDegree ≤ v.fixedDegree j := by
  have l (x q : K) (u : ℕ) := Diagram.power (edge_terms s x q).bound u
  rw [pinned,pack,Diagram.fixedDegree,add_assoc]
  exact (totalDegree_mul ..).trans (Nat.add_le_add (l _ _ _)
    ((totalDegree_mul ..).trans (Nat.add_le_add (l _ _ _) (l _ _ _))))

theorem pinned_top (v : Diagram) (s x y z r : K) (j : ℕ) :
    top (v.fixedDegree j) (pinned v s x y z r j) = common v s x y z j := by
  have l (x q : K) (u : ℕ) := Diagram.power (edge_terms s x q).bound u
  have a (x q : K) (u : ℕ) : top u (fixedEdge s x q^u) = (Star.line s x)^u := by
    simpa only [Nat.zero_add,one_mul,(edge_terms s x q).leading] using top_pow (edge_terms s x q).bound u
  have b := (totalDegree_mul ..).trans (Nat.add_le_add (l y 0 (v.q-j)) (l z r (v.r-j)))
  rw [pinned,pack,Diagram.fixedDegree,add_assoc,top_mul (l _ _ _) b,
    top_mul (l _ _ _) (l _ _ _),a,a,a]
  rfl

namespace Model
variable (w : Model o s)

def scale (_w : Model o s) (j : ℕ) := weightAt o.v s o.a o.b o.c o.d j
def divisor (j : ℕ) := C (w.scale j) * pinned o.v s w.x w.y w.z w.h j

theorem scale_ne (j : ℕ) : w.scale j ≠ 0 := w.orig.weight_ne j

theorem bound (j : ℕ) : (w.divisor j).totalDegree ≤ o.v.fixedDegree j := by
  rw [divisor,← smul_eq_C_mul]
  exact (totalDegree_smul_le ..).trans (pinned_bound _ _ _ _ _ _ _)

theorem leading (j : ℕ) : top (o.v.fixedDegree j) (w.divisor j) = o.v.G o.a o.b o.c o.d j := by
  rw [divisor,← smul_eq_C_mul,map_smul,pinned_top,smul_eq_C_mul,w.orig.fixed]
  rfl

theorem exact_degree (j : ℕ) : (w.divisor j).totalDegree = o.v.fixedDegree j := by
  have b := w.bound j
  by_contra! g
  have e := (vanish b).mpr (Or.inr (lt_of_le_of_ne b g))
  rw [w.leading] at e
  exact o.v.G_ne o.general _ e

end Model

end
end EPI.Quartet.Conic
