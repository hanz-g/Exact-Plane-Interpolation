import EPIFiniteRadialExpansion

/-! The radial fibre of the strict curve is obtained from the
univariate polynomial H(0,w). Representatives modulo r are the
ordinary remainders modulo this polynomial. -/
namespace EPI.Incidence.Coble.TwoWeights.Radial
noncomputable section
set_option autoImplicit false
open MvPolynomial
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam
universe u
variable {K : Type u} [Field K]

def onAxis (K : Type u) [Field K] : Bin K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval ![0,Polynomial.X]

def slope (K : Type u) [Field K] : Polynomial K →ₐ[K] Bin K :=
  Polynomial.aeval (X 1)

theorem axis_first (K : Type u) [Field K] : onAxis K (X 0) = 0 := aeval_X _ _
theorem axis_second (K : Type u) [Field K] : onAxis K (X 1) = Polynomial.X := aeval_X _ _

theorem section_axis (g : Polynomial K) : onAxis K (slope K g) = g := by
  have h : (onAxis K).comp (slope K) = AlgHom.id K (Polynomial K) := by
    ext
    simp only [AlgHom.comp_apply,slope,Polynomial.aeval_X,axis_second,AlgHom.id_apply]
  exact DFunLike.congr_fun h g

theorem axis_sub (g : Bin K) : X 0 ∣ g - slope K (onAxis K g) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    change X 0 ∣ algebraMap K (Bin K) a - slope K (onAxis K (algebraMap K (Bin K) a))
    rw [AlgHom.commutes,AlgHom.commutes,sub_self]
    exact dvd_zero _
  | add a b ha hb =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add ha hb
  | mul_X a j ha =>
    rw [map_mul,map_mul]
    fin_cases j
    · change X 0 ∣ a * X 0 - slope K (onAxis K a) * slope K (onAxis K (X 0))
      rw [axis_first,map_zero,mul_zero,sub_zero]
      exact dvd_mul_left _ _
    · change X 0 ∣ a * X 1 - slope K (onAxis K a) * slope K (onAxis K (X 1))
      rw [axis_second,show slope K Polynomial.X = X 1 from Polynomial.aeval_X _,← sub_mul]
      exact dvd_mul_of_dvd_left ha _

theorem axis_dvd (H g : Bin K) :
    res H (X 0) ∣ res H g ↔ onAxis K H ∣ onAxis K g := by
  constructor
  · rintro ⟨a,e⟩
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    have t : H ∣ g - X 0 * b := by
      rw [← res_zero,map_sub,map_mul,sub_eq_zero]
      exact e
    have u := map_dvd (onAxis K) t
    rwa [map_sub,map_mul,axis_first,zero_mul,sub_zero] at u
  · rintro ⟨a,e⟩
    have t := axis_sub (g - H * slope K a)
    rw [map_sub,map_mul,section_axis,e,sub_self,map_zero,sub_zero] at t
    have u := map_dvd (res H) t
    rwa [map_sub,map_mul,res_zero.mpr (dvd_refl _),zero_mul,sub_zero] at u

variable (H : Bin K) {m : ℕ}

def representatives (m : ℕ) : Polynomial.degreeLT K m →ₗ[K] Coord H :=
  (res H).toLinearMap.comp ((slope K).toLinearMap.comp (Polynomial.degreeLT K m).subtype)

theorem span_axis (hm : (onAxis K H).degree = m) (g : Coord H) :
    ∃ z, res H (X 0) ∣ g - representatives H m z := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective g
  have nz : onAxis K H ≠ 0 := by
    intro e
    rw [e,Polynomial.degree_zero] at hm
    exact WithBot.bot_ne_coe hm
  have h := Polynomial.degree_mod_lt (onAxis K f) nz
  rw [hm] at h
  refine ⟨⟨_,Polynomial.mem_degreeLT.mpr h⟩,?_⟩
  change res H (X 0) ∣ res H f - res H (slope K (onAxis K f % onAxis K H))
  rw [← map_sub,axis_dvd,map_sub,section_axis]
  exact ⟨_,(sub_eq_iff_eq_add'.mpr (EuclideanDomain.mod_add_div _ _).symm)⟩

theorem separate_axis (hm : (onAxis K H).degree = m) (z : Polynomial.degreeLT K m)
    (t : res H (X 0) ∣ representatives H m z) : z = 0 := by
  change res H (X 0) ∣ res H (slope K z) at t
  rw [axis_dvd,section_axis] at t
  apply Subtype.ext
  by_contra e
  have h := Polynomial.degree_le_of_dvd t e
  rw [hm] at h
  exact (Polynomial.mem_degreeLT.mp z.property).not_ge h

end
end EPI.Incidence.Coble.TwoWeights.Radial
