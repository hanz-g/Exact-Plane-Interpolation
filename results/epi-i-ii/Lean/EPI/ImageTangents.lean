import EPI.ImageSmooth

/-! The derivatives of both parametrized branches annihilate the implicit form. These are ordinary polynomial partials on the affine cone. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] {x : Point K} {F : H 3 K} {d : ℕ}

def along (x : Point K) (u v : Fin 2 → K) :=
  Marked.dTriple x (u 0) (u 1) (v 0) (v 1)

theorem vary_at (x : Point K) (u v : Fin 2 → K) :
    atRing x (vary u v) = vary (atPair x u) (along x u v) := by
  have t := atRing_map x (vary u v) (TrivSqZeroExt.fstHom K K K)
  funext i
  exact TrivSqZeroExt.ext (congrFun t i) rfl

theorem compose_aeval {R : Type*} [CommRing R] [Algebra K R] (u : Fin 2 → R)
    (x : Point K) (F : H 3 K) :
    aeval u (pull x F) = aeval (atRing x u) F := by
  suffices (aeval u).comp (pull x) = aeval (atRing x u) from DFunLike.congr_fun this F
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,pull_X,aeval_X,← atRing_poly]
  have t := atRing_map x (X : Fin 2 → H 2 K) (aeval u)
  simp only [aeval_X] at t
  exact congrFun t i

theorem follows (x : Point K) (u v : Fin 2 → K) (F : H 3 K) :
    diff u (pull x F) v = diff (atPair x u) F (along x u v) := by
  have t := compose_aeval (vary u v) x F
  rw [vary_at,aeval_jet,aeval_jet] at t
  exact congrArg TrivSqZeroExt.snd t

theorem diff_scale (u v : Fin 3 → K) (r : K) (a : F.IsHomogeneous d) :
    diff (r • u) F v = r^(d-1)*diff u F v := by
  simp only [diff,LinearMap.coe_mk,AddHom.coe_mk,a.pderiv.eval_smul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def run (i : Branch) : Fin 2 → K :=
  match i with
  | (none,true) => ![0,1]
  | _ => ![1,0]

def mark (x : Point K) (n : Node) := atPair x (branch x (n,false))
def velocity (x : Point K) (i : Branch) := along x (branch x i) (run i)

theorem mark_zero (a : Equation x F) (i : Node) : eval (mark x i) F = 0 := by
  rw [mark,← pull_at,a.vanishes,map_zero]

theorem mark_tangent (a : Equation x F) (o : Marked.Open x)
    (s : value Marked.system x = 0) (i : Node) (b : Bool) :
    diff (mark x i) F (velocity x (i,b)) = 0 := by
  have h : diff (atPair x (branch x (i,b))) F (velocity x (i,b)) = 0 := by
    rw [velocity,← follows,a.vanishes]
    simp [diff]
  cases b
  · exact h
  rw [mark,paired o s,diff_scale _ _ _ a.degree,h,mul_zero]

theorem branch_det (o : Marked.Open x) (i : Node) :
    Marked.determinant (mark x i) (velocity x (i,false)) (velocity x (i,true)) ≠ 0 := by
  cases i with
  | none =>
    change Marked.determinant (Marked.triple x 0 1) (Marked.dTriple x 0 1 1 0)
        (Marked.dTriple x 1 0 0 1) ≠ 0
    rw [(Marked.endpoints x).1,(Marked.tangent_at_endpoints x).1,
      (Marked.tangent_at_endpoints x).2,Marked.rows]
    have t : x 4 ≠ 0 := o.top
    have u : x 0 ≠ 0 := o.base
    simp [t,u]
  | some i => exact Marked.transverse o i

end
end EPI.Incidence.Image
