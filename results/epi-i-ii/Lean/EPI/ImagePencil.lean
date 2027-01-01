import EPI.ImageFibers

/-! The map of pairs defined by the two quadratic forms. Its fiber factors and derivative factor are exact identities in homogeneous coordinates. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] {x : Point K} {u v : Fin 2 → K}

def pencil (u : Fin 2 → K) : Fin 2 → K := ![u 0*u 0+2*u 1*u 1,u 0*u 1]
def involution (u : Fin 2 → K) : Fin 2 → K := ![2*u 1,u 0]
def pencilD (u v : Fin 2 → K) : Fin 2 → K :=
  ![2*u 0*v 0+4*u 1*v 1,u 0*v 1+u 1*v 0]

theorem pencil_jet (u v : Fin 2 → K) :
    let w := vary u v
    ![w 0*w 0+2*w 1*w 1,w 0*w 1] = vary (pencil u) (pencilD u v) := by
  dsimp only
  have two : (2:D K) = jet 2 0 := by
    rw [show (2:D K) = 1+1 from one_add_one_eq_two.symm]
    apply TrivSqZeroExt.ext <;> simp
    exact one_add_one_eq_two
  funext i
  fin_cases i <;> apply TrivSqZeroExt.ext <;>
    simp [vary,pencil,pencilD,two,jet_mul]
  ring

theorem pencil_fiber (u v : Fin 2 → K) :
    Parallel (pencil u) (pencil v) ↔ Parallel u v ∨ Parallel u (involution v) := by
  simp only [parallel_pair,← mul_eq_zero]
  rw [show wedge (pencil u) (pencil v) = wedge u v * wedge u (involution v) by
    simp [wedge,pencil,involution];ring]

theorem pencil_determinant (u v : Fin 2 → K) :
    wedge (pencilD u v) (pencil u) = wedge v u * wedge u (involution u) := by
  simp [wedge,pencil,pencilD,involution]
  ring

def Unramified (u : Fin 2 → K) : Prop :=
  ∀ v, ¬ Parallel v u → ¬ Parallel (pencilD u v) (pencil u)

theorem unramified (e : ¬ Parallel u (involution u)) : Unramified u := by
  intro v h
  rw [parallel_pair,pencil_determinant,← ne_eq]
  exact mul_ne_zero (mt parallel_pair.mpr h) (mt parallel_pair.mpr e)

theorem pencil_free [CharZero K] (e : u ≠ 0) : pencil u ≠ 0 := by
  intro h
  have a : u 0*u 0 + 2*u 1*u 1 = 0 := congrFun h 0
  have b : u 0*u 1 = 0 := congrFun h 1
  apply e
  rcases mul_eq_zero.mp b with z|z
  · simp [z] at a
    funext i
    fin_cases i
    · exact z
    exact a
  simp [z] at a
  funext i
  fin_cases i
  · exact a
  exact z

end
end EPI.Incidence.Image
