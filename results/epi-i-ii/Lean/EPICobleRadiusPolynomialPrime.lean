import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Ideal.Maps

/-! Primality of the radius coordinate ideal and its exact transport
by any ring equivalence. No native Rees or localization types here. -/
namespace EPI.CobleRadiusPrime

universe u v

theorem polynomial_radius_prime {K : Type u} [Field K] :
    (Ideal.span ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) K))).IsPrime := by
  let z : MvPolynomial (Fin 2) K := MvPolynomial.X (0 : Fin 2)
  let P : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {z}
  have hp : Prime z := MvPolynomial.prime_X (R := K) (i := (0 : Fin 2))
  change P.IsPrime
  refine ⟨?_,?_⟩
  · intro h
    have h1 : (1 : MvPolynomial (Fin 2) K) ∈ P := by
      rw [h]
      exact Submodule.mem_top
    exact hp.not_dvd_one (Ideal.mem_span_singleton.mp h1)
  · intro a b hab
    rcases hp.dvd_or_dvd (Ideal.mem_span_singleton.mp hab) with h | h
    · exact Or.inl (Ideal.mem_span_singleton.mpr h)
    · exact Or.inr (Ideal.mem_span_singleton.mpr h)

theorem span_prime_along_equiv {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (e : A ≃+* B) (a : A) (b : B) (h : e a = b)
    (hp : (Ideal.span {b}).IsPrime) : (Ideal.span {a}).IsPrime := by
  let f : A →+* B := e.toRingHom
  let P : Ideal A := Ideal.span {a}
  let Q : Ideal B := Ideal.span {b}
  have hf : Function.Bijective f := e.bijective
  have hMap : P.map f = Q := by
    change (Ideal.span {a}).map f = Ideal.span {b}
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x : B => Ideal.span ({x} : Set B)) h
  have hPre : Q.comap f = P :=
    (congrArg (Ideal.comap f) hMap).symm.trans (Ideal.comap_map_of_bijective f hf)
  let _ : Q.IsPrime := hp
  have hPrime : (Q.comap f).IsPrime := Ideal.IsPrime.comap f
  exact (congrArg (fun J : Ideal A => J.IsPrime) hPre).mp hPrime

end EPI.CobleRadiusPrime
