import BiranIINativeOriginalFirstDirectionStrictQuotient
import EPIActualAwayQuotientUnitComparison
import Mathlib.RingTheory.Localization.Away.Basic

/-! On a genuine principal-open of the actual marked Rees chart, the
same slope mark extends to the localization, and every actual thick
quotient retains the original coefficient readback. The proof uses
small rigid ring lemmas before specializing to the native chart. -/
namespace BiranII.NativeOriginalMovingDirectionPrincipalChart
open EPIOneMarkedRees EPI.Incidence.Coble.PlaneBlowup
open BiranII.NativeOriginalFirstDirectionMark
open BiranII.NativeOriginalFirstDirectionStrictQuotient
open EPI.ActualAwayQuotientUnitComparison
set_option autoImplicit false
noncomputable section
universe u

private theorem separator_unit_on_thick_quotient
    {S K : Type u} [CommRing S] [Field K] (ρ : S →+* K) (s c : S) (n : ℕ)
    (hs : ρ s ≠ 0) (hc : ρ c = (ρ s)⁻¹) :
    IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ)^n) s) := by
  let P := RingHom.ker ρ
  have hCoprime : IsCoprime P (Ideal.span ({s} : Set S)) := by
    apply Ideal.isCoprime_iff_exists.mpr
    refine ⟨1-s*c, ?_, s*c, ?_, sub_add_cancel _ _⟩
    · apply RingHom.mem_ker.mpr
      rw [map_sub,map_one,map_mul,hc,mul_inv_cancel₀ hs,sub_self]
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton s))
  have hPow : IsCoprime (P^n) (Ideal.span ({s} : Set S)) := by
    simpa only [pow_one] using
      (hCoprime.pow : IsCoprime (P^n) ((Ideal.span ({s} : Set S))^1))
  obtain ⟨u,hu,v,hv,he⟩ := Ideal.isCoprime_iff_exists.mp hPow
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hv
  let q := Ideal.Quotient.mk (P^n)
  have hq : q s * q a = 1 := by
    have hz := congrArg q he
    have hu0 : q u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu
    rw [map_add,hu0,zero_add,ha,map_mul,map_one] at hz
    exact hz
  exact ⟨⟨q s,q a,hq,(mul_comm _ _).trans hq⟩,rfl⟩

private theorem away_lift_kernel
    {S K : Type u} [CommRing S] [Field K] (ρ : S →+* K) (s : S)
    (hs : ρ s ≠ 0) :
    RingHom.ker (IsLocalization.Away.lift (S := Localization.Away s) (g := ρ)
      s (isUnit_iff_ne_zero.mpr hs)) =
      (RingHom.ker ρ).map (algebraMap S (Localization.Away s)) := by
  let T := Localization.Away s
  let g : S →+* T := algebraMap S T
  let ρ' : T →+* K := IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hs)
  let P := RingHom.ker ρ
  let Q := P.map g
  have hρ (a : S) : ρ' (g a) = ρ a :=
    IsLocalization.Away.lift_eq s (isUnit_iff_ne_zero.mpr hs) a
  change RingHom.ker ρ' = Q
  apply le_antisymm
  · intro z hz
    obtain ⟨m,a,ha⟩ := IsLocalization.Away.surj (S := T) s z
    have hGa0 : ρ' (g a) = 0 := by
      calc
        _ = ρ' (z * (g s)^m) := congrArg ρ' ha.symm
        _ = ρ' z * ρ' ((g s)^m) := map_mul ρ' _ _
        _ = _ := by rw [RingHom.mem_ker.mp hz,zero_mul]
    have hPa : a ∈ P := RingHom.mem_ker.mpr ((hρ a).symm.trans hGa0)
    have hGa : g a ∈ Q := Ideal.mem_map_of_mem g hPa
    have hUnit : IsUnit ((g s)^m) :=
      (IsLocalization.Away.algebraMap_isUnit (S := T) s).pow m
    let u := hUnit.unit
    have hu : (u : T) = (g s)^m := IsUnit.unit_spec hUnit
    have heZu : z * (u : T) = g a :=
      (congrArg (fun b : T => z*b) hu).trans ha
    have hZU : z * (u : T) ∈ Q := heZu.symm ▸ hGa
    have hZ : (↑u⁻¹ : T) * (z * (u : T)) = z := by
      calc
        _ = (↑u⁻¹ : T) * ((u : T) * z) := congrArg (fun b : T => (↑u⁻¹ : T)*b) (mul_comm _ _)
        _ = ((↑u⁻¹ : T) * (u : T)) * z := (mul_assoc _ _ _).symm
        _ = _ := by rw [Units.inv_mul,one_mul]
    exact hZ ▸ Ideal.mul_mem_left Q _ hZU
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    exact RingHom.mem_ker.mpr ((hρ a).trans (RingHom.mem_ker.mp ha))

private theorem away_lift_thick_jet_iff
    {S K : Type u} [CommRing S] [Field K] (ρ : S →+* K) (s : S) (n : ℕ)
    (hs : ρ s ≠ 0) (hu : IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ)^n) s)) (a : S) :
    nativeRingJetZero (IsLocalization.Away.lift (S := Localization.Away s) (g := ρ)
      s (isUnit_iff_ne_zero.mpr hs)) n (algebraMap S (Localization.Away s) a) ↔
    nativeRingJetZero ρ n a := by
  let T := Localization.Away s
  let g : S →+* T := algebraMap S T
  let ρ' : T →+* K := IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hs)
  let I := (RingHom.ker ρ)^n
  have hKer : RingHom.ker ρ' = (RingHom.ker ρ).map g :=
    away_lift_kernel ρ s hs
  have hK : (RingHom.ker ρ')^n = I.map g := by
    calc
      _ = ((RingHom.ker ρ).map g)^n := congrArg (fun J : Ideal T => J^n) hKer
      _ = _ := by
        change ((RingHom.ker ρ).map g)^n = ((RingHom.ker ρ)^n).map g
        rw [Ideal.map_pow]
  change Ideal.Quotient.mk ((RingHom.ker ρ')^n) (g a) = 0 ↔ Ideal.Quotient.mk I a = 0
  rw [hK]
  let e := actualAwayQuotientEquiv I s hu
  have he : e (Ideal.Quotient.mk (I.map g) (g a)) = Ideal.Quotient.mk I a :=
    actualAwayQuotientEquiv_coeff I s hu a
  constructor
  · intro h
    exact he.symm.trans ((congrArg e h).trans (map_zero e))
  · intro h
    apply e.injective
    exact he.trans (h.trans (map_zero e).symm)

variable {k : Type u} [Field k]

abbrev DirectionPrincipalChart (p : k × k) (i : Fin 2) (s : NativeChart p i) :=
  Localization.Away s

abbrev localizedDirectionCoefficient (p : k × k) (i : Fin 2) (s : NativeChart p i) :
    NativeChart p i →+* DirectionPrincipalChart p i s :=
  algebraMap (NativeChart p i) (DirectionPrincipalChart p i s)

def localizedDirectionEval (p : k × k) (i : Fin 2) (s : NativeChart p i) (t : k)
    (hs : directionEval p i t s ≠ 0) : DirectionPrincipalChart p i s →+* k :=
  IsLocalization.Away.lift (S := DirectionPrincipalChart p i s) (g := directionEval p i t)
    s (isUnit_iff_ne_zero.mpr hs)

theorem actual_localized_direction_eval_on_coefficient
    (p : k × k) (i : Fin 2) (s : NativeChart p i) (t : k)
    (hs : directionEval p i t s ≠ 0) (a : NativeChart p i) :
    localizedDirectionEval p i s t hs (localizedDirectionCoefficient p i s a) =
      directionEval p i t a :=
  IsLocalization.Away.lift_eq (S := DirectionPrincipalChart p i s) (g := directionEval p i t)
    s (isUnit_iff_ne_zero.mpr hs) a

private theorem direction_eval_on_chart_constant
    (p : k × k) (i : Fin 2) (t c : k) :
    directionEval p i t ((EPI.Incidence.Coble.PlaneBlowup.polynomialChart p i) (MvPolynomial.C c)) = c := by
  change MvPolynomial.eval (markCoordinate (0,t))
    ((EPI.Incidence.Coble.PlaneBlowup.polynomialChart p i).symm
      ((EPI.Incidence.Coble.PlaneBlowup.polynomialChart p i) (MvPolynomial.C c))) = c
  rw [RingEquiv.symm_apply_apply,MvPolynomial.eval_C]

theorem actual_native_direction_separator_unit_on_thick_quotient
    (p : k × k) (i : Fin 2) (s : NativeChart p i) (t : k) (n : ℕ)
    (hs : directionEval p i t s ≠ 0) :
    IsUnit (Ideal.Quotient.mk ((RingHom.ker (directionEval p i t))^n) s) :=
  separator_unit_on_thick_quotient (directionEval p i t) s
    ((EPI.Incidence.Coble.PlaneBlowup.polynomialChart p i) (MvPolynomial.C ((directionEval p i t s)⁻¹)))
    n hs (direction_eval_on_chart_constant p i t _)

theorem actual_localized_direction_kernel
    (p : k × k) (i : Fin 2) (s : NativeChart p i) (t : k)
    (hs : directionEval p i t s ≠ 0) :
    RingHom.ker (localizedDirectionEval p i s t hs) =
      (RingHom.ker (directionEval p i t)).map
        (algebraMap (NativeChart p i) (DirectionPrincipalChart p i s)) :=
  away_lift_kernel (directionEval p i t) s hs

theorem actual_localized_direction_thick_jet_iff
    (p : k × k) (i : Fin 2) (s : NativeChart p i) (t : k) (n : ℕ)
    (hs : directionEval p i t s ≠ 0) (a : NativeChart p i) :
    nativeRingJetZero (localizedDirectionEval p i s t hs) n
      (localizedDirectionCoefficient p i s a) ↔
    directionJetZero p i t n a :=
  away_lift_thick_jet_iff (directionEval p i t) s n hs
    (actual_native_direction_separator_unit_on_thick_quotient p i s t n hs) a

end
end BiranII.NativeOriginalMovingDirectionPrincipalChart
