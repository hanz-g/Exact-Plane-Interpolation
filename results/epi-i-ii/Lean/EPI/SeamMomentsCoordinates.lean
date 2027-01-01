import EPI.SeamMomentsProjective

/-! A direct two-frame comparison over all commutative rings, using the adjugate and the marked pole. -/
namespace EPI.Incidence.Coble.Moments
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastSmooth EPI.Incidence.Coble.FastContacts
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} [Fintype ι] {f g : ι → A} {a b : A} {x : Point K}
variable {e : FieldOfDefinition →+* K} {n : ℕ}

variable {I : Ideal A} {d x₀ : A}

structure Coordinates (A : Type*) [CommRing A] where
  p : A
  q : A
  r : A
  s : A
  det : IsUnit (p*s-q*r)

def Coordinates.firstRow (M : Coordinates A) (x y : A) := M.p*x + M.q*y
def Coordinates.secondRow (M : Coordinates A) (x y : A) := M.r*x + M.s*y

variable {M N : Coordinates A}

theorem Coordinates.scalar_test (l : Distinct f) (w : IsUnit (Fintype.card ι : A))
    (u : IsUnit (moment f 2)) (v : IsUnit (moment f 3))
    (h : ∀ x y, M.firstRow x y = 0 → N.firstRow x y = 0)
    (k : ∀ x y, productAt f (M.firstRow x y) (M.secondRow x y) = 0 →
      productAt f (N.firstRow x y) (N.secondRow x y) = 0) :
    IsUnit (N.p*M.s - N.q*M.r) ∧
      N.s*M.p - N.r*M.q = N.p*M.s - N.q*M.r ∧ N.r*M.s-N.s*M.r = 0 ∧ N.q*M.p-N.p*M.q = 0 := by
  have z : N.q*M.p - N.p*M.q = 0 := by
    have e := h (-M.q) M.p (by unfold firstRow;ring)
    unfold firstRow at e
    linear_combination e
  have e := projective_rigidity (a:=N.p*M.s-N.q*M.r) (b:=N.q*M.p-N.p*M.q)
    (c:=N.r*M.s-N.s*M.r) (d:=N.s*M.p-N.r*M.q) l w u v
  have r : IsUnit ((N.p*M.s-N.q*M.r)*(N.s*M.p-N.r*M.q) -
      (N.q*M.p-N.p*M.q)*(N.r*M.s-N.s*M.r)) := by
    convert N.det.mul M.det using 1
    ring
  suffices q : ∀ j, productAt f (N.p*M.s-N.q*M.r + (N.q*M.p-N.p*M.q)*f j)
      (N.r*M.s-N.s*M.r + (N.s*M.p-N.r*M.q)*f j) = 0 by
    obtain ⟨a,b,c⟩ := e r z q
    exact ⟨a,b,c,z⟩
  intro j
  have t := k (M.s-M.q*f j) (M.p*f j-M.r)
  have g : productAt f (M.firstRow (M.s-M.q*f j) (M.p*f j-M.r))
      (M.secondRow (M.s-M.q*f j) (M.p*f j-M.r)) = 0 := by
    convert scale_root f (M.p*M.s-M.q*M.r) j using 2 <;> simp only [firstRow,secondRow] <;> ring
  convert t g using 2 <;> simp only [firstRow,secondRow] <;> ring
end
end EPI.Incidence.Coble.Moments
