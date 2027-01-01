import EPI.SeamParameterResult

/-! Splitting homogeneous terms into the two generators of a marked point. -/
namespace EPI.Incidence.Coble.MixedInverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet Image MvPolynomial
open EPI.Incidence.Coble.NormalBase
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable {e : FieldOfDefinition →+* K} {x : Point K} {j : Ten} {n : Node}
variable {p : K × K} {F G : H 3 K} {d : ℕ} {Q : Quartics (point e)}
variable {u v w : Fin 2 → A} {P R : Fin 3 → A} {a b c : A} {i k : Fin 2}

def Through (p : K × K) (d : ℕ) (F : H 3 K) :=
  ∃ G H : Image.H 3 K, G.IsHomogeneous d ∧ H.IsHomogeneous d ∧
    F = originAt p 0 * G + originAt p 1 * H

theorem monomial_deg (p : K × K) (c : K) {a b n : ℕ} (h : a+b+n = d) :
    (C c * originAt p 0 ^ a * originAt p 1 ^ b * X 0 ^ n).IsHomogeneous d := by
  have t := (((isHomogeneous_C (Fin 3) c).mul ((origin_hom p 0).pow a)).mul
    ((origin_hom p 1).pow b)).mul (isHomogeneous_X_pow 0 n)
  simpa only [mul_one,one_mul,zero_add,h] using t

theorem through_term (p : K × K) (c : K) {a b n : ℕ}
    (h : a+b+n = d+1) (l : 1 ≤ a+b) :
    Through p d (C c * originAt p 0 ^ a * originAt p 1 ^ b * X 0 ^ n) := by
  cases a with
  | succ a =>
    exact ⟨_,0,monomial_deg p c (a:=a) (b:=b) (n:=n) (by omega), isHomogeneous_zero ..,
      by rw [pow_succ];ring⟩
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      exact ⟨0,_,isHomogeneous_zero ..,monomial_deg p c (a:=0) (b:=b) (n:=n) (by omega),
        by rw [pow_succ];ring⟩

theorem Through.add (l : Through p d F) (t : Through p d G) : Through p d (F+G) := by
  obtain ⟨g,h,y,z,rfl⟩ := l
  obtain ⟨a,b,r,s,rfl⟩ := t
  exact ⟨g+a,h+b,y.add r,z.add s,by ring⟩
end
end EPI.Incidence.Coble.MixedInverse
