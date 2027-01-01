import EPIPaperICommonNormalDirectionsBlowChart094
import TauCeti.RingTheory.Ideal.AffineBlowup.RegularPair
import EPIPaperICommonNormalDirectionsExceptionalCech094

/-! I, 2.6. The linear tangent residue on both actual exceptional charts. -/

namespace EPI.Incidence.NormalDirections.BlowChart
noncomputable section
set_option autoImplicit false
open TrivSqZeroExt
open scoped Classical
variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]

section
/-! Paper I, Proposition 2.6. The residue of a center motion as a polynomial on the actual exceptional fiber. -/
open RingTheory.Sequence Polynomial
variable (x y : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away x S]

abbrev Centre := A ⧸ Ideal.span ({x,y} : Set A)

abbrev exceptional :=
  Chart x y S ⧸ Ideal.span {down x y S x}

variable (h : IsWeaklyRegular A [x,y])

def line : exceptional x y S ≃ₐ[A] Polynomial (Centre x y) :=
  Ideal.affineBlowupQuotEquivPolynomial S h

include h

theorem line_slope :
    line x y S h (Ideal.Quotient.mk _ (ratio x y S)) = Polynomial.X :=
  Ideal.affineBlowupQuotEquivPolynomial_mk_divBy S h

theorem line_base (a : A) :
    line x y S h (Ideal.Quotient.mk _ (down x y S a)) =
      Polynomial.C (Ideal.Quotient.mk (Ideal.span ({x,y} : Set A)) a) := by
  exact (line x y S h).commutes a

/-- A vector with components (u,v) on the center gives the section
v − uT in the standard trivialization of the universal quotient. -/
theorem line_vector (u v : A) :
    line x y S h (Ideal.Quotient.mk _
      (down x y S v - down x y S u * ratio x y S)) =
      Polynomial.C (Ideal.Quotient.mk (Ideal.span ({x,y} : Set A)) v) -
      Polynomial.C (Ideal.Quotient.mk (Ideal.span ({x,y} : Set A)) u) * Polynomial.X := by
  rw [map_sub,map_mul,map_sub,map_mul,line_base,line_base,line_slope]

theorem line_field [Algebra K A] [Algebra K (Chart x y S)] [IsScalarTower K A (Chart x y S)]
    (D : Derivation K A A) :
    line x y S h (residueMap x y (ratio x y S)
      ((Algebra.linearMap A (Chart x y S)).compDer D)) =
      Polynomial.C (Ideal.Quotient.mk (Ideal.span ({x,y} : Set A)) (D y)) -
      Polynomial.C (Ideal.Quotient.mk (Ideal.span ({x,y} : Set A)) (D x)) * Polynomial.X :=
  line_vector x y S h (D x) (D y)
end

section
/-! Paper I, Proposition 2.6. Read both affine blowup charts over the same center. -/
open RingTheory.Sequence Polynomial
open EPI.Incidence.NormalDirections.Exceptional
open scoped Polynomial LaurentPolynomial
variable (x y : A) (f : A →+* B) (fx : f x = 0) (fy : f y = 0)

def centerRead : Centre x y →+* B :=
  Ideal.Quotient.lift _ f (by
    intro z hz
    have e : Ideal.span ({x,y} : Set A) ≤ RingHom.ker f := by
      rw [Ideal.span_le]
      rintro a ha
      rcases ha with rfl|ha
      · exact fx
      · rw [Set.mem_singleton_iff] at ha
        exact ha.symm ▸ fy
    exact e hz)

variable (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away x S]
  (h : IsWeaklyRegular A [x,y])

/-- Read the coefficient of a tangent vector in the residue field
or in any coefficient ring on the center. -/
def readLine : exceptional x y S →+* B[X] :=
  (Polynomial.mapRingHom (centerRead x y f fx fy)).comp (line x y S h).toRingHom

def vectorOnChart (u v : A) : exceptional x y S :=
  Ideal.Quotient.mk _ (down x y S v - down x y S u * ratio x y S)

theorem read_vector (u v : A) :
    readLine x y f fx fy S h (vectorOnChart x y S u v) = vector (f u) (f v) := by
  change Polynomial.map (centerRead x y f fx fy) (line x y S h
    (Ideal.Quotient.mk _ (down x y S v - down x y S u * ratio x y S))) = _
  rw [line_vector,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,
    Polynomial.map_X]
  rfl

variable (T : Type*) [CommRing T] [Algebra A T] [IsLocalization.Away y T]
  (hy : IsWeaklyRegular A [y,x])

theorem joint_readout (u v : A) :
    (readLine x y f fx fy S h (vectorOnChart x y S u v),
      readLine y x f fy fx T hy (vectorOnChart y x T v u)) =
      coordinates B (f u, f v) := by
  rw [read_vector,read_vector]
  rfl

/-- Reading the two tangent residues accounts for exactly the
compatible sections. Different lifts of the center values give
identical polynomials. -/
theorem realizes_iff (surj : Function.Surjective f) (p q : B[X]) :
    difference p q = 0 ↔
    ∃ u v : A, readLine x y f fx fy S h (vectorOnChart x y S u v) = p ∧
      readLine y x f fy fx T hy (vectorOnChart y x T v u) = q := by
  simp only [read_vector]
  constructor
  · intro e
    obtain ⟨⟨b,c⟩,⟨rfl,rfl⟩,_⟩ := (global_vectors p q).mp e
    obtain ⟨u,rfl⟩ := surj b
    obtain ⟨v,rfl⟩ := surj c
    exact ⟨u,v,rfl,rfl⟩
  · rintro ⟨u,v,rfl,rfl⟩
    exact vector_zero _ _
end

end
end EPI.Incidence.NormalDirections.BlowChart
