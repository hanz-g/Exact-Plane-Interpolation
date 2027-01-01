import EPIPaperISexticOriginalCobleDVRSelectedReesOpening
import EPIPaperISexticOriginalTaylorCoefficientReadback

/-! First-order translation of the literal fixed plane sextic by the
coefficient-one motion of an actual ordered marked arc, in the genuine
selected first-Rees chart modulo the square of its coefficient parameter.
The division by the radial old exceptional equation is not done here. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj BiranII HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
universe u w

private theorem eval₂_first_translate {k : Type u} {B : Type w} [CommRing k] [CommRing B]
    (c : k →+* B) (x d : Fin 2 → B) (e : B) (he : e * e = 0)
    (p : MvPolynomial (Fin 2) k) :
    MvPolynomial.eval₂Hom c (fun j => x j + e * d j) p =
      MvPolynomial.eval₂Hom c x p + e *
        (MvPolynomial.eval₂Hom c x (MvPolynomial.pderiv 0 p) * d 0 +
          MvPolynomial.eval₂Hom c x (MvPolynomial.pderiv 1 p) * d 1) := by
  let f := MvPolynomial.eval₂Hom c x
  let g := MvPolynomial.eval₂Hom c (fun j => x j + e * d j)
  have hx (j : Fin 2) : f (MvPolynomial.X j) = x j := MvPolynomial.eval₂Hom_X' _ _ _
  have hy (j : Fin 2) : g (MvPolynomial.X j) = x j + e*d j := MvPolynomial.eval₂Hom_X' _ _ _
  change g p = f p + e * (f (MvPolynomial.pderiv 0 p) * d 0 + f (MvPolynomial.pderiv 1 p) * d 1)
  induction p using MvPolynomial.induction_on with
  | C a => simp [f,g]
  | add a b ha hb =>
    simp only [map_add,ha,hb]
    ring
  | mul_X a j ha =>
    rw [map_mul,ha,hy j]
    simp only [MvPolynomial.pderiv_mul,map_mul,map_add,hx j]
    let D := f (MvPolynomial.pderiv 0 a) * d 0 + f (MvPolynomial.pderiv 1 a) * d 1
    calc
      (f a + e*D)*(x j+e*d j) =
          f a*x j+e*(D*x j+f a*d j)+(e*e)*(D*d j) := by ring
      _ = _ := by
        rw [he,zero_mul,add_zero]
        rcases ((show ∀ z : Fin 2, z = 0 ∨ z = 1 by decide) j) with rfl | rfl
        · simp only [D,MvPolynomial.pderiv_X_self,
            MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
            map_zero,map_one,mul_zero,mul_one,add_zero]
          ring
        · simp only [D,MvPolynomial.pderiv_X_self,
            MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
            map_zero,map_one,mul_zero,mul_one,add_zero]
          ring

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev B (t : actualReesIndex (J K v)) (s : Plane K) :=
  HomogeneousLocalization.Away (reesAlgebra.grade (J K v))
    (originalCobleDVRSelectedReesDenominator K v t s)
private abbrev τ (t : actualReesIndex (J K v)) (s : Plane K) : B K v t s :=
  originalCobleDVRSelectedChartCoeff K v t s PowerSeries.X
private abbrev M (t : actualReesIndex (J K v)) (s : Plane K) : Ideal (B K v t s) :=
  Ideal.span (Set.singleton ((τ K v t s)^2))

/-- The first-order correction on the *actual* selected first chart,
in its literal coefficient-square quotient. The two shifts are extracted
from the named graph for mark i, rather than from independent velocities. -/
theorem originalCobleDVRSelectedFirst_normal_translation
    (i : Fin 10) (t : actualReesIndex (J K v)) (s : Plane K) :
    let b := originalCobleDVRReesAwayCoeff K v
      (originalCobleDVRSelectedReesDenominator K v t s)
    let q := Ideal.Quotient.mk (M K v t s)
    let e := q (τ K v t s)
    let c := q.comp ((originalCobleDVRSelectedChartCoeff K v t s).comp
      (PowerSeries.C : K →+* PowerSeries K))
    let x := fun j : Fin 2 => q (b (MvPolynomial.X j))
    let w := (PowerSeries.coeff 1 (originalCobleDVRMarkedArc K v i).1,
      PowerSeries.coeff 1 (originalCobleDVRMarkedArc K v i).2)
    let f := MvPolynomial.eval₂Hom c x
    MvPolynomial.eval₂Hom c (fun j => x j - e * c (if j = 0 then w.1 else w.2))
        (literalOriginalY0Equation K) =
      f (literalOriginalY0Equation K) - e *
        (f (MvPolynomial.pderiv 0 (literalOriginalY0Equation K)) * c w.1 +
          f (MvPolynomial.pderiv 1 (literalOriginalY0Equation K)) * c w.2) := by
  let b := originalCobleDVRReesAwayCoeff K v
    (originalCobleDVRSelectedReesDenominator K v t s)
  let q := Ideal.Quotient.mk (M K v t s)
  let e := q (τ K v t s)
  let c := q.comp ((originalCobleDVRSelectedChartCoeff K v t s).comp
      (PowerSeries.C : K →+* PowerSeries K))
  let x := fun j : Fin 2 => q (b (MvPolynomial.X j))
  let w := (PowerSeries.coeff 1 (originalCobleDVRMarkedArc K v i).1,
      PowerSeries.coeff 1 (originalCobleDVRMarkedArc K v i).2)
  let f := MvPolynomial.eval₂Hom c x
  have hq : q ((τ K v t s)^2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have he : e*e=0 := by
    calc
      e*e = e^2 := (pow_two e).symm
      _ = q ((τ K v t s)^2) := (map_pow q (τ K v t s) 2).symm
      _ = 0 := hq
  change MvPolynomial.eval₂Hom c (fun j => x j-e*c (if j=0 then w.1 else w.2))
      (literalOriginalY0Equation K) = f (literalOriginalY0Equation K)-e*
      (f (MvPolynomial.pderiv 0 (literalOriginalY0Equation K))*c w.1+
        f (MvPolynomial.pderiv 1 (literalOriginalY0Equation K))*c w.2)
  let d := fun j : Fin 2 => -c (if j = 0 then w.1 else w.2)
  have hd₀ : d 0 = -c w.1 := rfl
  have hd₁ : d 1 = -c w.2 := by
    simp only [d,ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  have hxy : (fun j : Fin 2 => x j-e*c (if j=0 then w.1 else w.2)) =
      fun j => x j+e*d j := by
    funext j
    exact (sub_eq_add_neg _ _).trans (congrArg (x j + ·) (mul_neg _ _).symm)
  rw [hxy]
  calc
    _ = f (literalOriginalY0Equation K) + e *
        (f (MvPolynomial.pderiv 0 (literalOriginalY0Equation K)) * d 0 +
          f (MvPolynomial.pderiv 1 (literalOriginalY0Equation K)) * d 1) :=
      eval₂_first_translate c x d e he (literalOriginalY0Equation K)
    _ = _ := by rw [hd₀,hd₁]; ring

end EPIPaperISexticProj.E0AlgebraicSpecialization
