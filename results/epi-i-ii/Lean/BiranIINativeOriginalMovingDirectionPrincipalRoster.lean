import BiranIINativeOriginalMovingDirectionPrincipalChart
import BiranIINativeOriginalMovingDirectionNativeRosterRank

/-! The actual separator originates in the base plane, not a moving
slope. Its value on the chosen exceptional pivot is therefore fixed.
A finite set of frame coefficients on that same principal native
chart has a common denominator, and actual fat-quotient evaluations
are unchanged.  -/
namespace BiranII.NativeOriginalMovingDirectionPrincipalRoster
open EPIOneMarkedRees EPI.Incidence.Coble.PlaneBlowup
open BiranII.NativeOriginalFirstDirectionMark
open BiranII.NativeOriginalFirstDirectionStrictQuotient
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionNativeRoster
open BiranII.NativeOriginalMovingDirectionNativeRosterRank
open LinearMap
open scoped BigOperators Matrix
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k]
variable {J : Type w} [Fintype J]

theorem actual_direction_eval_on_original_plane_coefficient
    (p : k × k) (i : Fin 2) (t : k) (f : R k) :
    directionEval p i t (nativeCoeff p i f) = MvPolynomial.eval (markCoordinate p) f := by
  have hEval : (directionEval p i t).comp (nativeCoeff p i) =
      MvPolynomial.eval (markCoordinate p) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.eval (markCoordinate (0,t))
        ((EPI.Incidence.Coble.PlaneBlowup.polynomialChart p i).symm (nativeCoeff p i (MvPolynomial.C c))) =
          MvPolynomial.eval (markCoordinate p) (MvPolynomial.C c)
      simp only [original_map,blow_C,MvPolynomial.eval_C]
    · intro a
      change MvPolynomial.eval (markCoordinate (0,t))
        ((EPI.Incidence.Coble.PlaneBlowup.polynomialChart p i).symm (nativeCoeff p i (MvPolynomial.X a))) =
          MvPolynomial.eval (markCoordinate p) (MvPolynomial.X a)
      simp only [original_map,blow_X,map_add,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,
        show markCoordinate ((0 : k),t) (0 : Fin 2) = 0 from rfl,zero_mul,zero_add]
  exact DFunLike.congr_fun hEval f

private abbrev S (p : k × k) (i : Fin 2) := NativeChart p i
private abbrev T (p : k × k) (i : Fin 2) (f : R k) :=
  DirectionPrincipalChart p i (nativeCoeff p i f)
private abbrev j (p : k × k) (i : Fin 2) (f : R k) : S p i →+* T p i f :=
  localizedDirectionCoefficient p i (nativeCoeff p i f)

theorem actual_direction_base_separator_nonzero
    (p : k × k) (i : Fin 2) (f : R k)
    (hf : MvPolynomial.eval (markCoordinate p) f ≠ 0) (t : k) :
    directionEval p i t (nativeCoeff p i f) ≠ 0 :=
  fun h => hf ((actual_direction_eval_on_original_plane_coefficient p i t f).symm.trans h)

def nativeLocalizedDirectionRosterCoefficient
    (p : k × k) (i : Fin 2) (f : R k) (z : J → T p i f) (x : J → k) : T p i f :=
  ∑ a, j p i f (nativeCoeff p i (MvPolynomial.C (x a))) * z a

/-- Exact coefficient kernel on the genuinely localized native frame.
One common denominator is chosen for the whole fixed roster, independently
of the moving slope and order. -/
theorem actual_native_base_separator_localized_roster_point_kernel
    (p : k × k) (i : Fin 2) (f : R k)
    (hf : MvPolynomial.eval (markCoordinate p) f ≠ 0)
    (z : J → T p i f) :
    ∃ y : J → S p i, ∀ (n : ℕ) (t : k) (x : J → k),
      x ∈ ker ((nativeChartMovingDirectionMatrix p i n y).map
        (Polynomial.evalRingHom t)).mulVecLin ↔
      nativeRingJetZero
        (localizedDirectionEval p i (nativeCoeff p i f) t
          (actual_direction_base_separator_nonzero p i f hf t)) n
        (nativeLocalizedDirectionRosterCoefficient p i f z x) := by
  classical
  let s : S p i := nativeCoeff p i f
  let g : S p i →+* T p i f := j p i f
  obtain ⟨e,he⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers s) z
  have hY (a : J) : ∃ y : S p i, g y = g (e : S p i) * z a := by
    obtain ⟨y,hy⟩ := he a
    exact ⟨y,by simpa only [Algebra.smul_def] using hy⟩
  choose y hy using hY
  refine ⟨y,fun n t x => ?_⟩
  let N : S p i := ∑ a, nativeCoeff p i (MvPolynomial.C (x a)) * y a
  let Z : T p i f := nativeLocalizedDirectionRosterCoefficient p i f z x
  let hst := actual_direction_base_separator_nonzero p i f hf t
  let ρ' := localizedDirectionEval p i s t hst
  let q := Ideal.Quotient.mk ((RingHom.ker ρ')^n)
  have hSum : g N = g (e : S p i) * Z := by
    simp only [N,Z,nativeLocalizedDirectionRosterCoefficient,map_sum,map_mul,hy,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact @mul_left_comm (T p i f) (inferInstanceAs (CommSemigroup (T p i f)))
      (g (nativeCoeff p i (MvPolynomial.C (x a)))) (g (e : S p i)) (z a)
  have hEq : q (g N) = q (g (e : S p i)) * q Z :=
    (congrArg q hSum).trans (map_mul q _ _)
  have hU : IsUnit (q (g (e : S p i))) :=
    (IsLocalization.map_units (T p i f) e).map q
  let u := hU.unit
  have hu : (u : T p i f ⧸ (RingHom.ker ρ')^n) = q (g (e : S p i)) :=
    IsUnit.unit_spec hU
  have hzero : q (g N) = 0 ↔ q Z = 0 := by
    constructor
    · intro h
      have hP : q (g (e : S p i)) * q Z = 0 := hEq.symm.trans h
      have hP' : (u : T p i f ⧸ (RingHom.ker ρ')^n) * q Z = 0 :=
        (congrArg (fun a => a * q Z) hu).trans hP
      have hC := congrArg (fun a => (↑u⁻¹ : T p i f ⧸ (RingHom.ker ρ')^n) * a) hP'
      have hUCancel : (↑u⁻¹ : T p i f ⧸ (RingHom.ker ρ')^n) *
          ((u : T p i f ⧸ (RingHom.ker ρ')^n) * q Z) = q Z := by
        calc
          _ = ((↑u⁻¹ : T p i f ⧸ (RingHom.ker ρ')^n) * (u : T p i f ⧸ (RingHom.ker ρ')^n)) * q Z :=
            (@mul_assoc (T p i f ⧸ (RingHom.ker ρ')^n)
              (inferInstanceAs (Semigroup (T p i f ⧸ (RingHom.ker ρ')^n)))
              (↑u⁻¹ : T p i f ⧸ (RingHom.ker ρ')^n)
              (u : T p i f ⧸ (RingHom.ker ρ')^n) (q Z)).symm
          _ = _ := (congrArg (fun a => a * q Z) (Units.inv_mul u)).trans (one_mul _)
      exact hUCancel.symm.trans (hC.trans (mul_zero _))
    · intro h
      exact hEq.trans ((congrArg (fun a => q (g (e : S p i)) * a) h).trans (mul_zero _))
  have hJet := actual_native_chart_moving_direction_point_kernel p i n y t x
  have hRead := actual_localized_direction_thick_jet_iff p i s t n hst N
  exact hJet.trans (hRead.symm.trans hzero)

/-- The exact same localized coefficient family is tested on a single
finite native roster, for every order and every slope, and for each
three consecutive orders a common nonempty principal open. -/
theorem actual_native_base_separator_localized_roster_rank_open
    [CharZero k] (p : k × k) (i : Fin 2) (f : R k)
    (hf : MvPolynomial.eval (markCoordinate p) f ≠ 0)
    (z : J → T p i f) :
    ∃ y : J → S p i,
      (∀ (n : ℕ) (t : k) (x : J → k),
      x ∈ ker ((nativeChartMovingDirectionMatrix p i n y).map
        (Polynomial.evalRingHom t)).mulVecLin ↔
      nativeRingJetZero
        (localizedDirectionEval p i (nativeCoeff p i f) t
          (actual_direction_base_separator_nonzero p i f hf t)) n
        (nativeLocalizedDirectionRosterCoefficient p i f z x)) ∧
      (∀ n : ℕ, DirectionMatrixConvexData (fun m => nativeChartMovingDirectionMatrix p i m y) n) := by
  obtain ⟨y,hy⟩ := actual_native_base_separator_localized_roster_point_kernel p i f hf z
  exact ⟨y,hy,fun n => actual_native_chart_moving_direction_pointwise_discrete_convex p i n y⟩

end
end BiranII.NativeOriginalMovingDirectionPrincipalRoster
