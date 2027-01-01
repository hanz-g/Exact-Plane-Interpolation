import EPI.SexticJoinAxis

/-! Realize both odd diagrams with concrete auxiliary quartets. No one of
their three selected directions is the joining line. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Sextic
variable {p q r : K × K} {i j n : ℕ}

def v (b : Bool) : Diagram :=
  ⟨if b then .oddTriangle 1 else .oddStar 2,0,0,0⟩

def pair (K : Type*) [Field K] [CharZero K] (b : Bool) : Cluster K where
  v := v b
  a := (0,0)
  b := (1,1)
  c := (1,2)
  d := (2,-1)
  general := by constructor <;> norm_num [area]
  pace := ⟨1,by decide,1,one_ne_zero⟩

theorem top_line (p q : K × K) :
    top 1 (eqn p q) = C (q.1-p.1) * X 1 - C (q.2-p.2) * X 0 := by
  have z (i : Fin 2) (a : K) : top 1 (X i - C a) = (X i : R K) := by
    have u : top 1 (C a : R K) = 0 := by
      rw [top,homogeneousComponent_of_mem (isHomogeneous_C _ _),ite_eq_right (by decide)]
    rw [map_sub,u,sub_zero,top,homogeneousComponent_of_mem (isHomogeneous_X K _),ite_eq_left rfl]
  rw [eqn,← smul_eq_C_mul,← smul_eq_C_mul,map_sub,map_smul,map_smul,z,z,
      smul_eq_C_mul,smul_eq_C_mul]

variable [CharZero K]
def three (K : Type*) [Field K] [CharZero K] (b : Bool) :=
  (v b).D (pair K b).a (pair K b).b (pair K b).c (pair K b).d

theorem degree_three (K : Type*) [Field K] [CharZero K] (b : Bool) :
    (three K b).totalDegree = 3 :=
  ((v b).D_homogeneous ..).totalDegree ((v b).D_ne (pair K b).general)

theorem nonparallel (K : Type*) [Field K] [CharZero K] (b : Bool) :
    ¬ X 1 ∣ three K b := by
  intro h
  have z := map_dvd (eval (markCoordinate (B K))) h
  rw [eval_X,show markCoordinate (B K) 1 = 0 from rfl,zero_dvd_iff] at z
  cases b <;> norm_num [three,pair,v,Diagram.D,Diagram.edge,Core.star,top_line,
    show markCoordinate (B K) 0 = 1 from rfl,show markCoordinate (B K) 1 = 0 from rfl] at z

end Sextic

end
end EPI.Quartet
