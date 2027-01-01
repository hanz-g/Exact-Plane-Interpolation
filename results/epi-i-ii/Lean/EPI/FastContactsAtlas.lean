import EPI.FastContactsExceptional

/-! A projective direction is represented at most once in each radial chart. Two independent directions remain distinct on every overlap. -/
namespace EPI.Incidence.Coble.FastContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

open FastCurve
variable {b₀ b₁ : Bool} {Y : Fin 2 → Bin K}

def Represents (v : Fin 2 → K) (i : Fin 2) (z : Fin 2 → K) :=
  z 0 = 0 ∧ ∃ t : K, t ≠ 0 ∧ v = t • ray i (z 1)

theorem ray_cover (n : u ≠ 0) : ∃ i z, Represents u i z := by
  obtain ⟨i,d⟩ := Function.ne_iff.mp n
  have b : u i ≠ 0 := d
  refine ⟨i,![0,u i.rev / u i],rfl,u i,b,?_⟩
  funext k
  change u k = u i * ray i (u i.rev / u i) k
  by_cases c : k = i
  · rw [c,ray_eq,mul_one]
  have t : k = i.rev := by fin_cases k <;> fin_cases i <;> simp_all
  rw [t,ray_rev,mul_div_cancel₀ _ b]

theorem Represents.unique (a : Represents u i z) (b : Represents u i w) : z = w := by
  obtain ⟨m,x,r,t⟩ := a
  obtain ⟨n,y,_,l⟩ := b
  have k := congrFun (t.symm.trans l) i
  simp only [Pi.smul_apply,ray_eq,smul_eq_mul,mul_one] at k
  subst y
  have g := congrFun (t.symm.trans l) i.rev
  simp only [Pi.smul_apply,ray_rev,smul_eq_mul] at g
  have e := mul_left_cancel₀ r g
  funext j
  fin_cases j
  · exact m.trans n.symm
  · exact e

theorem Represents.same (a : Represents u i z) (b : Represents w i z) : wedge u w = 0 := by
  obtain ⟨_,x,_,rfl⟩ := a
  obtain ⟨_,y,_,rfl⟩ := b
  simp only [wedge,Pi.smul_apply,smul_eq_mul]
  ring

theorem Represents.cone (r : Represents u i z)
    (h : f ∈ markedIdeal p ^ d) (e : eval u (top d (shift p f)) = 0) :
    eval z (strict p i d f) = 0 := by
  obtain ⟨w,t,n,rfl⟩ := r
  have y : (top d (shift p f)).IsHomogeneous d := homogeneousComponent_isHomogeneous _ _
  rw [exceptional_value _ h w]
  rw [y.eval_smul] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ n)

end
end EPI.Incidence.Coble.FastContacts
