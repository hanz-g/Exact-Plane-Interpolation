import EPI.JetQuotient

/-! The ordinary quotient by the intersection of the marked powers,
its Chinese remainder coordinates, and interpolation with no degree bound. -/
namespace EPI.PolynomialJet
open EPIOneMarkedRees MvPolynomial BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K ι : Type*} [Field K]

theorem marked_coprime {p q : K × K} (h : p ≠ q) :
    IsCoprime (markedIdeal p) (markedIdeal q) := by
  have hd : ∃ i, markCoordinate q i ≠ markCoordinate p i := by
    by_contra! e
    exact h (Prod.ext (e 0).symm (e 1).symm)
  obtain ⟨i,hi⟩ := hd
  let a : R K := C (markCoordinate q i - markCoordinate p i)⁻¹
  refine Ideal.isCoprime_iff_exists.mpr
    ⟨a * markedGenerator p i,Ideal.mul_mem_left _ _ (markedGenerator_mem _ _),
      -(a * markedGenerator q i),neg_mem (Ideal.mul_mem_left _ _ (markedGenerator_mem _ _)),?_⟩
  rw [← sub_eq_add_neg,← mul_sub,markedGenerator,markedGenerator,sub_sub_sub_cancel_left,
    ← map_sub,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hi),map_one]

variable (n : ι → ℕ) (p : ι → K × K)

abbrev intersection := ⨅ i, markedIdeal (p i) ^ n i

def allClasses : R K →ₐ[K] LocalValues n p :=
  AlgHom.pi fun i => Ideal.Quotient.mkₐ K (markedIdeal (p i) ^ n i)

theorem allClasses_apply (f : R K) (i : ι) :
    allClasses n p f i = Ideal.Quotient.mk _ f := rfl

theorem allClasses_kernel :
    RingHom.ker (allClasses n p).toRingHom = intersection n p := by
  ext f
  rw [RingHom.mem_ker,funext_iff,intersection,Ideal.mem_iInf]
  exact forall_congr' fun i => Ideal.Quotient.eq_zero_iff_mem

variable [Finite ι] (hp : Function.Injective p)

omit [Finite ι] in
include hp in
theorem powers_coprime :
    Pairwise (Function.onFun IsCoprime (fun i => markedIdeal (p i) ^ n i)) :=
  fun _ _ h => (marked_coprime (hp.ne h)).pow

def residueEquiv : (R K ⧸ intersection n p) ≃ₐ[K] LocalValues n p where
  toRingEquiv := Ideal.quotientInfRingEquivPiQuotient _ (powers_coprime n p hp)
  map_smul' c y := by
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl

theorem residueEquiv_mk (f : R K) :
    residueEquiv n p hp (Ideal.Quotient.mk _ f) = allClasses n p f := rfl

include hp in
theorem allClasses_surj : Function.Surjective (allClasses n p) :=
  (residueEquiv n p hp).surjective.comp Ideal.Quotient.mk_surjective

def intersectionJet : (R K ⧸ intersection n p) ≃ₗ[K] Targets K n :=
  (residueEquiv n p hp).toLinearEquiv.trans (localJet n p)

theorem intersectionJet_mk (f : R K) (i : ι) :
    intersectionJet n p hp (Ideal.Quotient.mk _ f) i = readJet (p i) (n i) f :=
  quotientJet_mk (p i) (n i) f

theorem intersectionJet_polynomial {d : ℕ} (c : Lower K d) :
    intersectionJet n p hp (Ideal.Quotient.mk _ (polynomial K d c)) = atSites n p d c := by
  funext i
  rw [intersectionJet_mk,read_polynomial]
  rfl

omit [Finite ι] in
theorem polynomial_iff_intersection {d : ℕ} (c : Lower K d) :
    polynomial K d c ∈ intersection n p ↔ atSites n p d c = 0 := by
  rw [intersection,Ideal.mem_iInf,atSites_iff_ideal]

include hp in
theorem some_degree (v : Targets K n) :
    ∃ (D : ℕ) (c : Lower K (D+1)), atSites n p (D+1) c = v := by
  obtain ⟨a,rfl⟩ := (intersectionJet n p hp).surjective v
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
  have h : f ∈ range (polynomial K (f.totalDegree+1)) := by
    rw [polynomial_range,mem_restrictTotalDegree]
  obtain ⟨c,hc⟩ := h
  exact ⟨_,c,(intersectionJet_polynomial n p hp c).symm.trans
    (congrArg (fun g => intersectionJet n p hp (Ideal.Quotient.mk _ g)) hc)⟩

omit [Finite ι] in
theorem intersection_length [Fintype ι] (hq : Function.Injective p) :
    finrank K (R K ⧸ intersection n p) = jetLength n :=
  (intersectionJet n p hq).finrank_eq.trans (target_dimension _ _)

end
end EPI.PolynomialJet
