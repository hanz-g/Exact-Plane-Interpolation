import EPIPaperISexticOriginalCobleDVRMarkedArc
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! All orders of the actual original ten marked graphs over the one DVR.
There is no localization in which the DVR parameter becomes invertible. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIOneMarkedRees MvPolynomial
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private def dvrMarkShift (p : Marks K) (i : Fin 10) : Plane K ≃ₐ[Base K] Plane K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun a : Fin 2 => (X a : Plane K) + C (markCoordinate (p i) a)))
    (MvPolynomial.aeval (axis p i))
    (MvPolynomial.algHom_ext fun a => by simp [axis, AlgHom.comp_apply])
    (MvPolynomial.algHom_ext fun a => by
      simp [axis, AlgHom.comp_apply, MvPolynomial.algebraMap_eq])

omit [CharZero K] [IsAlgClosed K] in
private theorem dvrMarkShift_C (p : Marks K) (i : Fin 10) (r : Base K) :
    dvrMarkShift K p i (C r) = C r := (dvrMarkShift K p i).commutes r

omit [CharZero K] [IsAlgClosed K] in
private theorem dvrMarkShift_axis (p : Marks K) (i : Fin 10) (a : Fin 2) :
    dvrMarkShift K p i (axis p i a) = X a := by
  have hX : dvrMarkShift K p i (X a) = X a + C (markCoordinate (p i) a) := by
    change MvPolynomial.aeval (fun b : Fin 2 =>
      (X b : Plane K) + C (markCoordinate (p i) b)) (X a) = _
    exact MvPolynomial.aeval_X _ a
  rw [axis, map_sub, hX, dvrMarkShift_C, add_sub_cancel_right]

omit [CharZero K] [IsAlgClosed K] in
private theorem dvrMarkShift_map (p : Marks K) (i : Fin 10) :
    (mark p i).map (dvrMarkShift K p i).toRingHom = idealOfVars (Fin 2) (Base K) := by
  rw [mark, Ideal.map_span, idealOfVars, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext a
  exact dvrMarkShift_axis K p i a

omit [CharZero K] [IsAlgClosed K] in
private theorem dvrMarkPow_sat (p : Marks K) (i : Fin 10) (n : ℕ) (f : Plane K)
    (hf : C (PowerSeries.X : Base K) * f ∈ (mark p i)^n) : f ∈ (mark p i)^n := by
  let e := dvrMarkShift K p i
  let s : Base K := PowerSeries.X
  have he (g : Plane K) :
      e g ∈ (mark p i ^ n).map e.toRingHom ↔ g ∈ mark p i ^ n :=
    Ideal.apply_mem_of_equiv_iff (f := e.toRingEquiv) (I := mark p i ^ n) (x := g)
  have heq : (mark p i).map e.toRingHom = idealOfVars (Fin 2) (Base K) :=
    dvrMarkShift_map K p i
  have hmap : (mark p i ^ n).map e.toRingHom = idealOfVars (Fin 2) (Base K)^n := by
    rw [Ideal.map_pow, heq]
  have hs : e (C s) = C s := dvrMarkShift_C K p i s
  have hf' := (he (C s * f)).2 hf
  rw [hmap, map_mul, hs] at hf'
  apply (he f).1
  rw [hmap, mem_pow_idealOfVars_iff']
  intro a ha
  have h := (mem_pow_idealOfVars_iff' n (C s * e f)).1 hf' a ha
  rw [MvPolynomial.coeff_C_mul] at h
  exact (mul_eq_zero.mp h).resolve_left PowerSeries.X_ne_zero

theorem originalCobleDVRMarkedCenter_pow_eq_iInf (v : Fin 10 → K × K) (n : ℕ) :
    center (originalCobleDVRMarkedArc K v)^n =
      ⨅ i, (mark (originalCobleDVRMarkedArc K v) i)^n := by
  let p := originalCobleDVRMarkedArc K v
  have hprod : center p = ∏ i, mark p i :=
    center_product p (originalCobleDVRMarkedArc_central_injective K v)
  have hcop : Pairwise fun i j => IsCoprime (mark p i ^ n) (mark p j ^ n) := by
    intro i j hij
    exact (originalCobleDVRMarkedArc_pairwise_coprime K v hij).pow
  have hfin : (∏ i ∈ (Finset.univ : Finset (Fin 10)), mark p i ^ n) =
      ⨅ i ∈ (Finset.univ : Finset (Fin 10)), mark p i ^ n := by
    apply Ideal.prod_eq_iInf_of_pairwise_isCoprime
    intro i _ j _ hij
    exact hcop hij
  change center p ^ n = ⨅ i, mark p i ^ n
  exact (congrArg (fun J : Ideal (Plane K) => J ^ n) hprod).trans
    ((Finset.prod_pow Finset.univ n (mark p)).symm.trans
      (by simpa only [Finset.mem_univ, iInf_pos] using hfin))

theorem originalCobleDVRMarkedCenter_pow_saturated (v : Fin 10 → K × K) (n : ℕ)
    (f : Plane K) (hf : C (PowerSeries.X : Base K) * f ∈
      center (originalCobleDVRMarkedArc K v)^n) :
    f ∈ center (originalCobleDVRMarkedArc K v)^n := by
  rw [originalCobleDVRMarkedCenter_pow_eq_iInf K v n] at hf ⊢
  exact Ideal.mem_iInf.mpr fun i => dvrMarkPow_sat K _ i n f (Ideal.mem_iInf.mp hf i)

theorem originalCobleDVRMarkedCenter_pow_specializes (v : Fin 10 → K × K) (n : ℕ) :
    (center (originalCobleDVRMarkedArc K v)^n).map
      (MvPolynomial.map (PowerSeries.constantCoeff (R := K))) =
        OriginalCobleOldCoordinateCenter K ^ n := by
  rw [Ideal.map_pow, originalCobleDVRMarkedCenter_specializes K v]

end EPIPaperISexticProj.E0AlgebraicSpecialization
