import EPI.TorsionDirections
import EPI.TorsionEquations

/-! The special and generic jet filtrations attached to the same class. For each positive tensor power the two square tests are compatible in every sufficiently high degree. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {x : Fin 2 → K} {y : Fin 2 → L}

variable {k d n : ℕ}

structure Frame (p : Place S K L) (v : Ten → K × K) (w : Ten → L × L) (a : Div)
    (f : R K) (g : R L) (x : Fin 2 → K) (y : Fin 2 → L) : Prop where
  marks : MarkedPair p v w
  inj : Function.Injective v
  null : Null a
  left : Actual v a f
  right : Actual w a g
  prime : Prime f
  prime' : Prime g
  curve : Coeff p f g
  direction : Direction f x
  direction' : Direction g y
  linear : Coeff p (vanishAt x) (vanishAt y)
  first : h0 v a = 1
  first' : h0 w a = 1
  second : h0 v (a+a) = 2
  full : Full v a
  full' : Full w a

variable (t : Frame p v w a f g x y)
include t

theorem Frame.degree : f.totalDegree = g.totalDegree := by
  exact_mod_cast t.left.degree.trans t.right.degree.symm

theorem Frame.test (n : 0 < k) :
    ∃ c : ℕ, ∀ d : ℕ, c ≤ d →
      Stable v f a k d ∧ Stable v f a k (d+d) ∧
      Compatible (quotientLink p f g) (tower v f a k) (tower w g a k)
        (res f (vanishAt x)) (res g (vanishAt y)) d := by
  obtain ⟨b,l⟩ := eventually_stable t.left t.null t.inj n
  obtain ⟨j,q⟩ := eventually_stable t.right t.null (t.marks.inj t.inj) n
  refine ⟨b+j,fun d h => ?_⟩
  have m := l d (by omega)
  have r := l (d+d) (by omega)
  have z := multiple_degree t.null.degree.le k
  refine ⟨m,r,⟨⟨_,_,t.linear,rfl,rfl⟩,linear_bounded z x v f d,
    linear_bounded z y w g d,m.square r,?_,?_,t.marks.restrictLift m.jets _ _,
    t.marks.restrictLift r.jets _ _,quotient_reflection t.curve t.left.nz _ _,
    quotient_reflection t.curve t.left.nz _ _⟩⟩
  · rw [m.size,(q d (by omega)).size,t.degree]
  rw [r.size,(q (d+d) (by omega)).size,t.degree]

end
end EPI.Incidence.Coble.Torsion
