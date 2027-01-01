import EPI.SeamMarkedPlanePullback

/-! The centre has the intersection of the ten radial ideals as its full affine ideal. -/
namespace EPI.Incidence.Coble.ProjectiveMarks
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
def generators (w : Fin 2 → R) : Ideal (Polys R) := Ideal.span (Set.range (delta w))

theorem difference (w : Fin 2 → R) (f : Polys R) :
    f - C (MvPolynomial.eval w f) ∈ generators w := by
  induction f using MvPolynomial.induction_on with
  | C a =>
      rw [eval_C,sub_self]
      exact Ideal.zero_mem _
  | add f g hf hg =>
      rw [map_add,map_add,add_sub_add_comm]
      exact add_mem hf hg
  | mul_X f i hf =>
      rw [map_mul,eval_X,map_mul]
      have d : delta w i ∈ generators w := Ideal.subset_span (Set.mem_range_self _)
      convert add_mem ((generators w).mul_mem_left f d)
        ((generators w).mul_mem_left (C (w i)) hf) using 1
      unfold delta
      ring

theorem generators_eq (w : Fin 2 → R) : pointIdeal w = generators w := by
  apply le_antisymm
  · intro f hf
    have t := difference w f
    rw [RingHom.mem_ker.mp hf,map_zero,sub_zero] at t
    exact t
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact delta_mem w i

theorem simultaneous (W : Ten → Fin 2 → R) :
    RingHom.ker (readings W) = ⨅ j, generators (W j) := by
  ext f
  simp only [Ideal.mem_iInf,← generators_eq,pointIdeal,RingHom.mem_ker]
  exact funext_iff

end
end EPI.Incidence.Coble.ProjectiveMarks
