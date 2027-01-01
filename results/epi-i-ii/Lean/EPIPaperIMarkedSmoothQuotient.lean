import EPIPaperIMarkedSmoothDual

/-! A local criterion for a quotient cut out by independently movable equations. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
variable {K P Q : Type*} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

variable {g : ι → P} {ρ : P →+* K}

theorem Onto.origin (h : Onto ρ g) : Ideal.span (Set.range g) ≤ RingHom.ker ρ := by
  obtain ⟨w,r⟩ := h 0
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [SetLike.mem_coe,RingHom.mem_ker,← r.1,r.2]
  rfl

theorem Onto.quotient [PerfectField K] [Algebra K P] [IsLocalRing P]
    [Algebra.FormallySmooth K P] [Module.Finite P Ω[P⁄K]] [Fintype ι]
    (r : Function.Surjective ρ) (h : Onto ρ g)
    {J : Ideal P} (e : J = Ideal.span (Set.range g)) :
    Algebra.FormallySmooth K (P ⧸ J) := by
  have s : J ≤ RingHom.ker ρ := e ▸ h.origin
  have : Nontrivial (P ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (RingHom.ker_ne_top ρ) s)
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  refine TauCeti.formallySmooth_of_ker_eq_span_of_sum_mul_mem_sq (P:=P) (g:=g)
    Ideal.Quotient.mk_surjective ?_ ?_
  · exact (Ideal.mk_ker (I:=J)).trans e
  rw [← ker_eq_maximalIdeal ρ r]
  exact h.independent

end
end EPI.Incidence.Coble.MarkedSmooth
