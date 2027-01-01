import EPI.AsymptoticUniform

/-! Real replacement, orthogonality and the numerical margin of Part II §11. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology

variable {J I : Type*} {D : Type*}

def ray (r : ℝ) (m : D → ℕ) : D → ℝ := fun i => (m i : ℝ) / r

def countSq [Fintype D] (x : D → ℝ) : ℝ := ∑ i, x i ^ 2

def radius [Fintype D] (m : D → ℕ) := Real.sqrt (normSq m : ℝ)

def unit [Fintype D] (m : D → ℕ) := ray (radius m) m

def hadamard (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(x 0 + x 1 + x 2 + x 3)/2,
    |x 0 + x 1 - x 2 - x 3|/2,
    |x 0 + x 2 - x 1 - x 3|/2,
    |x 0 + x 3 - x 1 - x 2|/2]

abbrev Input (J I : Type*) := Labels J I → ℝ

def transform (x : Input J I) : Input J I :=
  Sum.elim (fun j => x (.inl j)) (fun z => hadamard (fun k => x (.inr (z.1,k))) z.2)

def spread (x : Input J I) (i : I) :=
  x (.inr (i,1)) + x (.inr (i,2)) + x (.inr (i,3))

def excess (x : Input J I) (i : I) := x (.inr (i,0)) - spread x i

def cost [Fintype J] [Fintype I] (x : Input J I) :=
  2 * (∑ i, spread x i) + ∑ j, x (.inl j)

def kappa [Fintype J] [Fintype I] (x : Input J I) := (∑ i, x i) - 3

theorem block_square (x : Fin 4 → ℝ) :
    ∑ j, hadamard x j ^ 2 = ∑ j, x j ^ 2 := by
  simp [hadamard,Fin.sum_univ_succ,div_pow,sq_abs]
  ring

theorem isometry [Fintype I] [Fintype J] (x : Input J I) :
    countSq (transform x) = countSq x := by
  simp only [countSq,Labels,Fintype.sum_sum_type,Fintype.sum_prod_type,transform,
    Sum.elim_inl,Sum.elim_inr,block_square]

theorem radius_sq [Fintype D] (m : D → ℕ) : radius m ^ 2 = (normSq m : ℝ) :=
  Real.sq_sqrt (by positivity)

theorem ray_square [Fintype D] (m : D → ℕ) (r : ℝ) :
    countSq (ray r m) = (normSq m : ℝ) / r ^ 2 := by
  simp [countSq,ray,normSq,mul_pow,inv_pow,div_eq_mul_inv,Finset.sum_mul]

theorem unit_square [Fintype D] (m : D → ℕ) (h : 0 < radius m) : countSq (unit m) = 1 := by
  rw [unit,ray_square,← radius_sq,div_self (pow_ne_zero _ h.ne')]

theorem budget_eq [Fintype I] [Fintype J] (x : Input J I) :
    (∑ i, excess x i) - kappa x = 3 - cost x := by
  simp only [excess,spread,kappa,cost,Labels,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fin.sum_univ_succ,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp
  ring

theorem continuous_transform : Continuous (transform (J:=J) (I:=I)) := by
  apply continuous_pi
  rintro (j|⟨i,k⟩)
  · exact continuous_apply _
  · fin_cases k <;> simp [transform,hadamard] <;> fun_prop

theorem continuous_cost [Fintype J] [Fintype I] :
    Continuous (cost (J:=J) (I:=I)) := by unfold cost spread; fun_prop

theorem continuous_excess (i : I) :
    Continuous (fun x : Input J I => excess x i) := by unfold excess spread; fun_prop

end
end EPI.Quartet.Asymptotic
