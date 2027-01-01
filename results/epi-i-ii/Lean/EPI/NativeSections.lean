import EPI.PolynomialJet

/-! The original space of bounded-degree polynomials with all native
two-chart tests. No infinitude, genericity or separability condition is
needed. This identifies the space of *given* ambient polynomials. -/
namespace EPI.PolynomialJet
open EPIOneMarkedRees MvPolynomial BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K ι : Type*} [Field K] {d D : ℕ}

theorem every_index (u : Fin 2 →₀ ℕ) :
    ∃ j : Fin (Finsupp.degree u + 1), index j.val j.rev.val = u := by
  let j : Fin (Finsupp.degree u + 1) := ⟨u 0, by rw [degree_eq];omega⟩
  have h : j.rev.val = u 1 := by
    have a := (rev_total j).trans (degree_eq u)
    exact Nat.add_left_cancel (a : u 0 + _ = u 0 + u 1)
  exact ⟨j,by rw [h];exact index_eta _⟩

theorem jet_iff_ideal (c : Lower K d) (p : K × K) (m : ℕ) :
    truncatedJet p m d c = 0 ↔ polynomial K d c ∈ markedIdeal p ^ m := by
  rw [marked_iff]
  constructor
  · intro h x y hxy
    let i : Fin m := ⟨x+y,hxy⟩
    let j : Fin (i.val+1) := ⟨x,by dsimp [i];omega⟩
    have hj : j.rev.val = y := Nat.add_left_cancel (rev_total j : x + _ = x+y)
    have e := coefficient_jet p c i j
    rw [hj,h] at e
    exact e
  · intro h
    funext i j
    rw [← coefficient_jet]
    exact h _ _ (by rw [rev_total];exact i.isLt)

theorem atSites_iff_ideal (c : Lower K d) (n : ι → ℕ) (p : ι → K × K) :
    atSites n p d c = 0 ↔ ∀ i, polynomial K d c ∈ markedIdeal (p i) ^ n i := by
  rw [funext_iff]
  exact forall_congr' fun i => jet_iff_ideal c _ _

theorem atSites_iff_native (c : Lower K d) (n : ι → ℕ) (p : ι → K × K) :
    atSites n p d c = 0 ↔ ∀ i, ∀ j : Fin 2,
      nativeCoeff (p i) j (polynomial K d c) ∈
        (markedIdeal (p i) ^ n i).map (nativeCoeff (p i) j) := by
  rw [atSites_iff_ideal]
  exact forall_congr' fun i => (twoNativeCharts_contraction _ _ _).symm

theorem polynomial_coeff (c : Lower K d) (i : Fin d) (j : Fin (i.val+1)) :
    (polynomial K d c).coeff (index j.val j.rev.val) = c i j := by
  change (∑ t : Fin d, ∑ l : Fin (t.val+1),
    monomial (index l.val l.rev.val) (c t l)).coeff _ = _
  simp only [coeff_sum,coeff_monomial,index_eq]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ h
      exact ite_eq_right (fun e => h (Fin.ext e.1))
    · simp
  · intro t _ h
    apply Finset.sum_eq_zero
    intro l _
    refine ite_eq_right fun e => h (Fin.ext ?_)
    rw [← rev_total l,← rev_total j,e.1,e.2]
  · simp

theorem polynomial_injective (K : Type*) [Field K] (d : ℕ) :
    Function.Injective (polynomial K d) := by
  intro c e h
  funext i j
  rw [← polynomial_coeff c,← polynomial_coeff e,h]

theorem polynomial_degree (c : Lower K (D+1)) :
    (polynomial K (D+1) c).totalDegree ≤ D := by
  change (∑ t : Fin (D+1), ∑ j : Fin (t.val+1),
    monomial (index j.val j.rev.val) (c t j)).totalDegree ≤ D
  refine totalDegree_finsetSum_le fun t _ => totalDegree_finsetSum_le fun j _ => ?_
  apply (totalDegree_monomial_le _ _).trans
  change Finsupp.degree (index j.val j.rev.val) ≤ D
  rw [index_degree,rev_total]
  exact Nat.lt_succ_iff.mp t.isLt

theorem high_coeff {f : R K} (hf : f.totalDegree ≤ D) (u : Fin 2 →₀ ℕ)
    (hu : D < Finsupp.degree u) : f.coeff u = 0 := by
  by_contra h
  exact hu.not_ge ((le_totalDegree (mem_support_iff.mpr h)).trans hf)

/-- The old layers are all monomials of total degree at most D, not
only a set of representatives in the algebra of polynomial functions. -/
theorem polynomial_range (K : Type*) [Field K] (D : ℕ) :
    range (polynomial K (D+1)) = restrictTotalDegree (Fin 2) K D := by
  ext f
  rw [mem_restrictTotalDegree]
  constructor
  · rintro ⟨c,rfl⟩
    exact polynomial_degree c
  · intro hf
    let c : Lower K (D+1) := fun _ j => f.coeff (index j.val j.rev.val)
    refine ⟨c,MvPolynomial.ext _ _ fun u => ?_⟩
    by_cases hu : Finsupp.degree u ≤ D
    · obtain ⟨j,hj⟩ := every_index u
      let i : Fin (D+1) := ⟨_,Nat.lt_succ_of_le hu⟩
      exact (congrArg (fun a => (polynomial K (D+1) c).coeff a) hj.symm).trans
        ((polynomial_coeff c i j).trans (congrArg (fun a => f.coeff a) hj))
    · rw [high_coeff (polynomial_degree c) u (lt_of_not_ge hu),high_coeff hf u (lt_of_not_ge hu)]

def bounded (K : Type*) [Field K] (D : ℕ) :
    Lower K (D+1) ≃ₗ[K] restrictTotalDegree (Fin 2) K D :=
  (LinearEquiv.ofInjective _ (polynomial_injective K (D+1))).trans
    (LinearEquiv.ofEq _ _ (polynomial_range K D))

def system (n : ι → ℕ) (p : ι → K × K) (D : ℕ) : Submodule K (R K) :=
  restrictTotalDegree (Fin 2) K D ⊓ ⨅ i, ((markedIdeal (p i)) ^ (n i)).restrictScalars K

theorem mem_system (n : ι → ℕ) (p : ι → K × K) (D : ℕ) (f : R K) :
    f ∈ system n p D ↔ f.totalDegree ≤ D ∧ ∀ i, f ∈ markedIdeal (p i) ^ n i := by
  rw [system,Submodule.mem_inf,mem_restrictTotalDegree,Submodule.mem_iInf]
  rfl

theorem native_system (n : ι → ℕ) (p : ι → K × K) (D : ℕ) (f : R K) :
    f ∈ system n p D ↔ f.totalDegree ≤ D ∧ ∀ i, ∀ j : Fin 2,
      nativeCoeff (p i) j f ∈ (markedIdeal (p i) ^ n i).map (nativeCoeff (p i) j) := by
  rw [mem_system]
  exact and_congr_right fun _ => forall_congr' fun i => (twoNativeCharts_contraction _ _ _).symm

theorem image_system (n : ι → ℕ) (p : ι → K × K) (D : ℕ) :
    (ker (atSites n p (D+1))).map (polynomial K (D+1)) = system n p D := by
  ext f
  rw [mem_system]
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨polynomial_degree c,(atSites_iff_ideal c n p).mp (mem_ker.mp hc)⟩
  · rintro ⟨hd,hf⟩
    have h : f ∈ range (polynomial K (D+1)) := by
      rw [polynomial_range,mem_restrictTotalDegree]
      exact hd
    obtain ⟨c,rfl⟩ := h
    exact ⟨c,mem_ker.mpr ((atSites_iff_ideal c n p).mpr hf),rfl⟩

def systemEquiv (n : ι → ℕ) (p : ι → K × K) (D : ℕ) :
    ker (atSites n p (D+1)) ≃ₗ[K] system n p D :=
  (Submodule.equivMapOfInjective _ (polynomial_injective K (D+1)) _).trans
    (LinearEquiv.ofEq _ _ (image_system n p D))

theorem systemEquiv_apply (n : ι → ℕ) (p : ι → K × K) (D : ℕ)
    (c : ker (atSites n p (D+1))) :
    (systemEquiv n p D c).val = polynomial K (D+1) c.val := rfl

theorem system_dimension (n : ι → ℕ) (p : ι → K × K) (D : ℕ) :
    finrank K (system n p D) = planeDim n p (D+1) :=
  (systemEquiv n p D).finrank_eq.symm

end
end EPI.PolynomialJet
