import EPI.CobleDoubleZero
import Mathlib.RingTheory.Nullstellensatz

/-! Closed points detect nonzero functions on a prime affine plane curve, and admit nonzero tangent vectors even if the curve is singular there. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {p : K × K} {f g : R K} {m n : ℕ}

open Image Module

def onPoint {T : Type*} [CommRing T] [Algebra K T] (P : Fin 2 → T)
    (h : aeval P f = 0) : Coord f →ₐ[K] T :=
  Ideal.Quotient.liftₐ _ (aeval P) fun x hx => by
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul,h,zero_mul]

theorem onPoint_res {T : Type*} [CommRing T] [Algebra K T] (P : Fin 2 → T)
    (h : aeval P f = 0) (g : R K) : onPoint P h (res f g) = aeval P g := rfl

theorem closed [IsAlgClosed K] (h : Prime f) {x : Coord f} (t : x ≠ 0) :
    ∃ P : Fin 2 → K, ∃ u : aeval P f = 0, onPoint P u x ≠ 0 := by
  let : (ideal f).IsPrime := (Ideal.span_singleton_prime h.ne_zero).mpr h
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal f) x
  by_contra! b
  apply t
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=K) (ideal f)]
  intro P u
  exact b P (u f (Ideal.subset_span (Set.mem_singleton _)))

theorem tangent (f : R K) (P : Fin 2 → K) :
    ∃ u, u ≠ 0 ∧ diff P f u = 0 := by
  apply kernel_member
  simp

theorem at_tangent (P u : Fin 2 → K) (h : aeval P f = 0) (z : diff P f u = 0) :
    aeval (vary P u) f = 0 := by
  rw [aeval_eq_eval] at h
  rw [aeval_jet,h,z,jet_zero]

theorem fst_onPoint (P u : Fin 2 → K) (h : aeval P f = 0) (z : diff P f u = 0)
    (x : Coord f) : (onPoint _ (at_tangent P u h z) x).fst = onPoint _ h x := by
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal f) x
  change (aeval (vary P u) g).fst = aeval P g
  rw [aeval_jet,jet_fst,aeval_eq_eval]

end
end EPI.Incidence.Coble
