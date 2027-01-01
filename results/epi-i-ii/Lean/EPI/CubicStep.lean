import EPI.NineCubic

/-! Add precisely δ = 3D−Σ nᵢ auxiliary simple tests along the curve.
Their joint kernel is the cubic times the residual system. -/
namespace EPI.Cubic
open MvPolynomial EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false

def more (r δ : ℕ) : Fin r ⊕ Fin δ → ℕ :=
  Sum.elim label (fun i => r + label i)

theorem more_injective (r δ : ℕ) : Function.Injective (more r δ) := by
  rintro (i|i) (j|j) h <;> simp [more,label] at h ⊢ <;> omega

theorem more_pos (r δ : ℕ) (i : Fin r ⊕ Fin δ) : 0 < more r δ i := by
  cases i <;> simp [more,label]

variable {K : Type*} [Field K] {r : ℕ} (n : Fin r → ℕ) (D δ : ℕ)

def prior (i : Fin r) := n i - 1

def nextPoint (K : Type*) [Field K] (r : ℕ) (i : Fin δ) : K × K :=
  point ((r + label i : ℕ) : K)

def extra (K : Type*) [Field K] :
    system n (onCurve K r) D →ₗ[K] (Fin δ → K) where
  toFun f i := eval (markCoordinate (nextPoint δ K r i)) f.val
  map_add' f g := by funext i;exact map_add _ f.val g.val
  map_smul' a f := by
    funext i
    change eval _ (a • f.val) = a * eval _ f.val
    rw [Algebra.smul_def,map_mul]
    exact congrArg (· * _) (eval_C a)

theorem residual_iff (t : K) (m : ℕ) (g : R K) :
    curve K * g ∈ markedIdeal (point t) ^ m ↔ g ∈ markedIdeal (point t) ^ (m-1) := by
  cases m with
  | zero => simp [Ideal.one_eq_top]
  | succ j => exact residual t g j

theorem residual_system (hD : 3 ≤ D) (g : R K) :
    curve K * g ∈ system n (onCurve K r) D ↔
      g ∈ system (prior n) (onCurve K r) (D-3) := by
  rw [mem_system,mem_system]
  refine and_congr ?_ (forall_congr' fun i => residual_iff _ _ g)
  by_cases hg : g = 0
  · simp [hg]
  · rw [totalDegree_mul_of_isDomain (curve_ne_zero K) hg,curve_degree]
    omega

theorem curve_extra (g : R K) (h : curve K * g ∈ system n (onCurve K r) D) :
    extra n D δ K ⟨_,h⟩ = 0 := by
  funext i
  change eval (markCoordinate (nextPoint δ K r i)) (curve K * g) = 0
  rw [map_mul,eval_curve,nextPoint,point,sub_self,zero_mul]

theorem extra_factor [CharZero K] (hD : 0 < D) (hδ : 3 * D ≤ (∑ i, n i) + δ)
    (f : system n (onCurve K r) D) (hf : extra n D δ K f = 0) :
    curve K ∣ f.val := by
  obtain ⟨hd,h⟩ := (mem_system n _ D _).mp f.property
  let m := Sum.elim n (fun _ : Fin δ => 1)
  apply natural_lossless (more r δ) m (more_injective _ _) (more_pos _ _) hD _ f.val hd
  · rintro (i|i)
    · exact h i
    · change f.val ∈ markedIdeal (nextPoint δ K r i) ^ 1
      rw [pow_one,MarkedCenter.vanishes]
      exact congrFun hf i
  · simpa [Fintype.sum_sum_type,m] using hδ

def multiply (K : Type*) [Field K] (hD : 3 ≤ D) :
    system (prior n) (onCurve K r) (D-3) →ₗ[K] ker (extra n D δ K) where
  toFun g := ⟨⟨_,(residual_system n D hD g.val).mpr g.property⟩,curve_extra _ _ _ _ _⟩
  map_add' g h := Subtype.ext (Subtype.ext (mul_add _ g.val h.val))
  map_smul' a g := Subtype.ext (Subtype.ext (mul_smul_comm a (curve K) g.val))

theorem multiply_bijective (K : Type*) [Field K] [CharZero K] (hD : 3 ≤ D)
    (hδ : 3 * D ≤ (∑ i, n i) + δ) :
    Function.Bijective (multiply n D δ K hD) := by
  constructor
  · exact fun _ _ e => Subtype.ext (curve_cancel (congrArg (fun x => x.val.val) e))
  · rintro ⟨f,hf⟩
    obtain ⟨g,hg⟩ := extra_factor n D δ (by omega) hδ f (mem_ker.mp hf)
    have hm : curve K * g ∈ system n (onCurve K r) D := hg ▸ f.property
    exact ⟨⟨g,(residual_system n D hD _).mp hm⟩,Subtype.ext (Subtype.ext hg.symm)⟩

theorem dimension_bound (K : Type*) [Field K] [CharZero K] (hD : 3 ≤ D)
    (hδ : 3 * D ≤ (∑ i, n i) + δ) :
    planeDim n (onCurve K r) (D+1) ≤
      δ + planeDim (prior n) (onCurve K r) (D-3+1) := by
  let : FiniteDimensional K (system n (onCurve K r) D) :=
    Module.Finite.equiv (systemEquiv n _ _)
  let e := LinearEquiv.ofBijective _ (multiply_bijective n D δ K hD hδ)
  rw [← system_dimension,← system_dimension (prior n),e.finrank_eq,
    ← (extra n D δ K).finrank_range_add_finrank_ker]
  have h := (range (extra n D δ K)).finrank_le
  rw [finrank_pi,Fintype.card_fin] at h
  exact Nat.add_le_add_right h _

end
end EPI.Cubic
