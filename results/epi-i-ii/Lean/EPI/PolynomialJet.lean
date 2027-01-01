import EPIOneMarkedReesContraction
import EPI.JetRank
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! Actual ambient polynomials in the two *ordered* variables from the
collaborating Rees chart. Coefficients after translation recover every
entry of the existing Hasse jet map over an arbitrary field. -/
namespace EPI.PolynomialJet
open EPIOneMarkedRees MvPolynomial BiranII
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {d : ℕ}

def index (x y : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 x + Finsupp.single 1 y

@[simp] theorem index_fst (x y : ℕ) : index x y 0 = x := by simp [index]
@[simp] theorem index_snd (x y : ℕ) : index x y 1 = y := by simp [index]

@[simp] theorem index_eta (u : Fin 2 →₀ ℕ) : index (u 0) (u 1) = u := by
  ext i
  fin_cases i <;> simp

@[simp] theorem index_eq {x y a b : ℕ} : index x y = index a b ↔ x = a ∧ y = b := by
  refine ⟨fun h => ⟨?_,?_⟩,fun ⟨h,g⟩ => by rw [h,g]⟩
  · simpa using DFunLike.congr_fun h 0
  · simpa using DFunLike.congr_fun h 1

@[simp] theorem index_degree (x y : ℕ) : Finsupp.degree (index x y) = x+y := by
  rw [index,map_add,Finsupp.degree_single,Finsupp.degree_single]

theorem degree_eq (u : Fin 2 →₀ ℕ) : Finsupp.degree u = u 0 + u 1 := by
  simpa using index_degree (u 0) (u 1)

theorem index_monomial (c : K) (x y : ℕ) :
    monomial (index x y) c = C c * X 0 ^ x * X 1 ^ y := by
  rw [index,monomial_add_single,C_mul_X_pow_eq_monomial]

def polynomial (K : Type*) [Field K] (d : ℕ) : Lower K d →ₗ[K] R K where
  toFun c := ∑ t : Fin d, ∑ j : Fin (t.val+1), monomial (index j.val j.rev.val) (c t j)
  map_add' c e := by simp [Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum,smul_monomial]

theorem polynomial_apply (c : Lower K d) :
    polynomial K d c = ∑ t : Fin d, ∑ j : Fin (t.val+1),
      C (c t j) * X 0 ^ j.val * X 1 ^ j.rev.val := by
  simp only [polynomial,LinearMap.coe_mk,AddHom.coe_mk,index_monomial]

theorem polynomial_value (c : Lower K d) (p : K × K) :
    eval (markCoordinate p) (polynomial K d c) = planeValue c p := by
  rw [polynomial_apply]
  simp only [map_sum,map_mul,map_pow,eval_C,eval_X,planeValue,homValue]
  rfl

/-- Move precisely the input mark to the origin. -/
def shift (p : K × K) : R K ≃ₐ[K] R K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun i => (X i : R K) + C (markCoordinate p i)))
    (MvPolynomial.aeval (markedGenerator p))
    (MvPolynomial.algHom_ext fun i => by simp [markedGenerator,AlgHom.comp_apply])
    (MvPolynomial.algHom_ext fun i => by
      simp [markedGenerator,AlgHom.comp_apply,MvPolynomial.algebraMap_eq])

theorem shift_X (p : K × K) (i : Fin 2) :
    shift p (X i) = X i + C (markCoordinate p i) := aeval_X _ _

theorem shift_C (p : K × K) (c : K) : shift p (C c) = C c :=
  (shift p).commutes c

theorem map_marked (p : K × K) :
    (markedIdeal p).map (shift p).toRingHom = idealOfVars (Fin 2) K := by
  rw [markedIdeal,Ideal.map_span,idealOfVars,← Set.range_comp]
  congr 2
  funext i
  change shift p (X i - C (markCoordinate p i)) = X i
  rw [map_sub,shift_X,shift_C,add_sub_cancel_right]

theorem marked_iff (p : K × K) (m : ℕ) (f : R K) :
    f ∈ markedIdeal p ^ m ↔
      ∀ x y : ℕ, x+y < m → (shift p f).coeff (index x y) = 0 := by
  have h := Ideal.apply_mem_of_equiv_iff (f := (shift p).toRingEquiv)
    (I := markedIdeal p ^ m) (x := f)
  change shift p f ∈ (markedIdeal p ^ m).map (shift p).toRingHom ↔ _ at h
  rw [← h, Ideal.map_pow,map_marked,mem_pow_idealOfVars_iff']
  constructor
  · intro hz x y hxy
    exact hz _ (by rwa [index_degree])
  · intro hz u hu
    rw [degree_eq] at hu
    simpa using hz _ _ hu

theorem axis_power (a : K) (i : Fin 2) (m : ℕ) :
    (X i + C a : R K)^m =
      ∑ u ∈ Finset.range (m+1), C (digit a m u) * X i ^ u := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [digit,map_mul,map_pow,C_eq_natCast]
  ring

theorem translated_monomial (p : K × K) (c : K) (a b : ℕ) :
    shift p (C c * X 0 ^ a * X 1 ^ b) =
      ∑ x ∈ Finset.range (a+1), ∑ y ∈ Finset.range (b+1),
        monomial (index x y) (c * (digit p.1 a x * digit p.2 b y)) := by
  rw [map_mul,map_mul,map_pow,map_pow,shift_X,shift_X,shift_C,axis_power,axis_power,
    Finset.mul_sum _ _ (C c),Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [index_monomial,map_mul,map_mul]
  change C c * (C (digit p.1 a x) * X 0 ^ x) * (C (digit p.2 b y) * X 1 ^ y) = _
  ring

theorem translated_coeff (p : K × K) (c : K) (a b x y : ℕ) :
    (shift p (C c * X 0 ^ a * X 1 ^ b)).coeff (index x y) =
      c * (digit p.1 a x * digit p.2 b y) := by
  rw [translated_monomial]
  simp only [coeff_sum,coeff_monomial,index_eq]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      have hl : b < y := by simpa using h
      simp [digit,Nat.choose_eq_zero_of_lt hl]
  · intro i _ hi
    simp [hi]
  · intro h
    have hl : a < x := by simpa using h
    simp [digit,Nat.choose_eq_zero_of_lt hl]

theorem coefficient_jet (p : K × K) (c : Lower K d) {m : ℕ}
    (i : Fin m) (j : Fin (i.val+1)) :
    (shift p (polynomial K d c)).coeff (index j.val j.rev.val) =
      truncatedJet p m d c i j := by
  rw [polynomial_apply]
  simp only [map_sum,coeff_sum,translated_coeff,truncatedJet,LinearMap.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  change _ = ((∑ l : Fin (t.val+1), c t l • deltaJet p l.val l.rev.val i.val) : Layer K i.val) j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,deltaJet]

end
end EPI.PolynomialJet
