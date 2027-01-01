import EPIPaperISexticOriginalCobleDVRSecondAmbientCoverByCentralPairs

/-! On the actual degree-one native exceptional chart, replacing the
other generator by a linear combination modulo the square of the
same centre changes the ratio by the reduced affine substitution.
The base coefficients are the original quotient coefficients. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open BiranII
open scoped Polynomial
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t s s' : actualReesIndex I)

private theorem native_rees_generator_mul_left_injective :
    Function.Injective
      (fun z : actualReesChart I t => algebraMap A (actualReesChart I t) t.val * z) := by
  let L := Localization.Away t.val
  let C := I.affineBlowup t.val L
  let e := reesActualChartToAffineBlowup I t
  let k : actualReesChart I t →ₐ[A] L := C.val.comp e.toAlgHom
  have hk : Function.Injective k := Subtype.val_injective.comp e.injective
  let δ : actualReesChart I t := algebraMap A (actualReesChart I t) t.val
  have hδ : IsUnit (k δ) :=
    (congrArg IsUnit (k.commutes t.val)).mpr (IsLocalization.Away.algebraMap_isUnit (S := L) t.val)
  intro u v h
  have hm : k δ * k u = k δ * k v :=
    (map_mul k δ u).symm.trans ((congrArg k h).trans (map_mul k δ v))
  exact hk (hδ.mul_left_cancel hm)

theorem nativeExceptional_ratio_changes_by_conormal_affine_transition (a b : A)
    (h : s'.val - (a * s.val + b * t.val) ∈ I ^ 2) :
    nativeExceptionalChartQuotient I t (reesChartRatio I t s') =
      nativeExceptionalChartBase I t (Ideal.Quotient.mk I a) *
        nativeExceptionalChartQuotient I t (reesChartRatio I t s) +
      nativeExceptionalChartBase I t (Ideal.Quotient.mk I b) := by
  let B := actualReesChart I t
  let u : A →+* B := algebraMap A B
  let δ : B := u t.val
  let x := reesChartRatio I t s
  let x' := reesChartRatio I t s'
  let R := x' - (u a * x + u b)
  let Q := nativeExceptionalChartQuotient I t
  let k := nativeExceptionalChartBase I t
  let n := Ideal.Quotient.mk I
  let w := s'.val - (a * s.val + b * t.val)
  have hx : δ * x = u s.val := cobleSecondNativeChart_ratio_relation I t s
  have hx' : δ * x' = u s'.val := cobleSecondNativeChart_ratio_relation I t s'
  have hmul : δ * R = u w := by
    calc
      _ = δ * x' - (u a * (δ * x) + u b * δ) := by
        dsimp only [R]
        ring
      _ = u s'.val - (u a * u s.val + u b * u t.val) :=
        congrArg₂ (· - ·) hx' (congrArg (fun z => u a * z + u b * δ) hx)
      _ = _ := by simp only [w, map_add, map_mul, map_sub]
  have hPow : (I ^ 2).map u = Ideal.span (Set.singleton (δ ^ 2)) :=
    actualReesChart_power_principal I t 2
  have hm : u w ∈ Ideal.span (Set.singleton (δ ^ 2)) :=
    (congrArg (fun J : Ideal B => u w ∈ J) hPow).mp (Ideal.mem_map_of_mem u h)
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp hm
  have hh : δ * R = δ * (δ * d) :=
    hmul.trans (hd.trans (by simp only [pow_two, mul_assoc]))
  have hR : R = δ * d := native_rees_generator_mul_left_injective I t hh
  have h0 : Q R = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨d,hR⟩)
  have hbase (z : A) : Q (u z) = k (n z) :=
    RingHom.congr_fun (Ideal.quotientMap_comp_mk
      (Ideal.map_le_iff_le_comap.mp (actualReesChart_ideal_principal I t).le)).symm z
  apply sub_eq_zero.mp
  have H : Q R = Q x' - (k (n a) * Q x + k (n b)) := by
    change Q (x' - (u a * x + u b)) = _
    rw [map_sub, map_add, map_mul, hbase a, hbase b]
  exact H.symm.trans h0

end EPIPaperI.CobleSecondBlowupChart

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev A (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  Γ(originalCobleDVRFirstGlued K v,r.U.val)
private abbrev J (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  (originalCobleDVRSecondCenter K v).ideal r.U

theorem originalCobleDVRSecondW_tau_chart_conormal_coordinate
    (r : OriginalCobleDVRSecondCentralPairIndex K v) (g' : actualReesIndex (J K v r))
    (a b : A K v r)
    (h : g'.val - (a * r.tg.val + b * r.tτ.val) ∈ (J K v r) ^ 2)
    (E : nativeExceptionalChartRing (J K v r) r.tτ ≃+* (A K v r ⧸ J K v r)[X])
    (hBase : ∀ z : A K v r ⧸ J K v r,
      E (nativeExceptionalChartBase (J K v r) r.tτ z) = Polynomial.C z)
    (hX : E (nativeExceptionalChartQuotient (J K v r) r.tτ
      (reesChartRatio (J K v r) r.tτ r.tg)) = Polynomial.X) :
    E (nativeExceptionalChartQuotient (J K v r) r.tτ (reesChartRatio (J K v r) r.tτ g')) =
      Polynomial.C (Ideal.Quotient.mk (J K v r) a) * Polynomial.X +
        Polynomial.C (Ideal.Quotient.mk (J K v r) b) := by
  have he := congrArg E
    (nativeExceptional_ratio_changes_by_conormal_affine_transition (J K v r) r.tτ r.tg g' a b h)
  exact he.trans (by rw [map_add, map_mul, hBase, hBase, hX])

end EPIPaperISexticProj.E0AlgebraicSpecialization
