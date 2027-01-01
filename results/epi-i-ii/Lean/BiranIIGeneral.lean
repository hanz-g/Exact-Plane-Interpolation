import BiranIIRegular

/-! Meeting arbitrary principal open sets and the distinct-point locus
    by one affine line. -/
namespace BiranII
open Filter Polynomial
noncomputable section
variable {K ι : Type*} [Field K]

def joinConfig (r s : ι → K × K) (t : K) (i : ι) : K × K :=
  r i + t • (s i - r i)

theorem join_zero (r s : ι → K × K) : joinConfig r s 0 = r := by
  funext i
  simp [joinConfig]

theorem join_one (r s : ι → K × K) : joinConfig r s 1 = s := by
  funext i
  simp [joinConfig]

def along (x y : K) : K[X] := C x + X * C (y-x)

theorem along_eval (r s : ι → K × K) (t : K) (j : ι × Bool) :
    (along (components r j) (components s j)).eval t =
      components (joinConfig r s t) j := by
  rcases j with ⟨i,b⟩
  cases b <;> simp [along,components,joinConfig]

def lineCert (P : MvPolynomial (ι × Bool) K) (r s : ι → K × K) : K[X] :=
  MvPolynomial.eval₂Hom C (fun j => along (components r j) (components s j)) P

theorem lineCert_eval (P : MvPolynomial (ι × Bool) K) (r s : ι → K × K) (t : K) :
    (lineCert P r s).eval t = MvPolynomial.eval (components (joinConfig r s t)) P := by
  let f : MvPolynomial (ι × Bool) K →+* K[X] :=
    MvPolynomial.eval₂Hom C (fun j => along (components r j) (components s j))
  have h : (evalRingHom t).comp f = MvPolynomial.eval (components (joinConfig r s t)) := by
    ext j
    · simp [f]
    · simpa [f] using along_eval r s t j
  exact DFunLike.congr_fun h P

theorem join_good (P : MvPolynomial (ι × Bool) K) (r s : ι → K × K) (a : K)
    (h : MvPolynomial.eval (components (joinConfig r s a)) P ≠ 0) :
    ∀ᶠ t : K in cofinite, MvPolynomial.eval (components (joinConfig r s t)) P ≠ 0 := by
  have ne : lineCert P r s ≠ 0 := by
    intro eq
    rw [← lineCert_eval,eq,eval_zero] at h
    exact h rfl
  refine (eventually_cofinite_not_isRoot ne).mono ?_
  intro t ht
  rw [← lineCert_eval]
  exact ht

theorem common_open [Infinite K] {R S : (ι → K × K) → Prop}
    (hR : principalGood R) (hS : principalGood S) :
    principalGood (fun x => R x ∧ S x) := by
  obtain ⟨P,⟨r,hr⟩,a⟩ := hR
  obtain ⟨Q,⟨s,hs⟩,b⟩ := hS
  obtain ⟨t,ht,hu⟩ := ((join_good P r s 0 (by rw [join_zero]; exact hr)).and
    (join_good Q r s 1 (by rw [join_one]; exact hs))).exists
  refine ⟨P*Q, ⟨joinConfig r s t, by rw [map_mul]; exact mul_ne_zero ht hu⟩,?_⟩
  intro p hp
  rw [map_mul] at hp
  exact ⟨a p (left_ne_zero_of_mul hp), b p (right_ne_zero_of_mul hp)⟩

end
end BiranII
