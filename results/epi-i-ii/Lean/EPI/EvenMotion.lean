import EPI.EvenProduct

/-! Identification of every multiplication image of the prescribed
pencil with a transported even subspace. The parameter choice works
for arbitrary finite lists of tests, even in different degrees. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}


open EPI.Leading EPI.Matching EPI.Polar Filter Conic
namespace SplitPencil
variable {p r k x y z t l n : K} {v : Diagram}

variable [CharZero K]

theorem moved (h : General a b c d) (ht : t ≠ 0)
    (u : Squares p r (t^2) a b c d) (m : ℕ) :
    (evenTerms K m).map (binaryMotion _ p r t ht).toLinearMap = window a b c d m := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [evenTerms,Submodule.map_span,Submodule.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    have z := u.product h i
    apply (Submodule.smul_mem_iff _ (pow_ne_zero (2*m) ht)).mp
    exact ⟨_,z,term_coeff _ _ ht i (pencil_forms h _ z)⟩
  · rw [LinearEquiv.finrank_map_eq,terms_rank]
    exact (Submodule.finrank_map_le _ _).trans_eq (pencil_rank h m)

theorem positioned {ι : Type*} [Finite ι] (o : Cluster K) {m : ι → ℕ}
    (U : ∀ i, Submodule K (Layer K (2*m i))) :
    ∃ u : Choice o, ∀ i, codim (window u.a u.b u.c u.d (m i)) = m i ∧
      transverse (U i) (window u.a u.b u.c u.d (m i)) := by
  have e := simultaneous_motion U (fun i => evenTerms K (m i))
  obtain ⟨p,q,g⟩ := (e.and (choices o)).exists
  obtain ⟨r,q,g⟩ := (q.and g).exists
  have nz : ∀ᶠ t : K in cofinite, t ≠ 0 := (Set.finite_singleton 0).compl_mem_cofinite
  obtain ⟨t,ht,q,u,h⟩ := (nz.and (q.and g)).exists
  refine ⟨u,fun i => ?_⟩
  rw [← moved u.general ht h (m i)]
  refine ⟨?_,q ht i⟩
  rw [codim,LinearEquiv.finrank_map_eq,terms_rank]
  simp only [Layer,Module.finrank_pi,Fintype.card_fin]
  omega

end SplitPencil

end
end EPI.Quartet
