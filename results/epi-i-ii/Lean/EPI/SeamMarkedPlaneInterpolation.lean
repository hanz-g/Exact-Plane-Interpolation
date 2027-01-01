import EPI.SeamMarkedPlaneEnds

/-! The ten evaluation kernels are pairwise comaximal over the arc, including on the closed fibre. -/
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
abbrev Polys (R : Type u) [CommRing R] := MvPolynomial (Fin 2) R

def pointIdeal (w : Fin 2 → R) : Ideal (Polys R) := RingHom.ker (MvPolynomial.eval w)

theorem delta_mem (w : Fin 2 → R) (i : Fin 2) : delta w i ∈ pointIdeal w :=
  RingHom.mem_ker.mpr ((evaluate w w i).trans (sub_self _))

theorem coprime (p : Apart w v) : IsCoprime (pointIdeal w) (pointIdeal v) := by
  obtain ⟨i,d⟩ := p
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply Ideal.eq_top_of_isUnit_mem _ _ (d.map (MvPolynomial.C (σ := Fin 2)))
  rw [map_sub,show C (v i) - C (w i) = delta w i - delta v i by unfold delta; abel]
  exact sub_mem (Ideal.mem_sup_left (delta_mem w i)) (Ideal.mem_sup_right (delta_mem v i))

def readings (W : Ten → Fin 2 → R) : Polys R →+* (Ten → R) :=
  RingHom.pi fun j => MvPolynomial.eval (W j)

theorem all_values (d : Separated W) : Function.Surjective (readings W) := by
  intro f
  let I := fun j => pointIdeal (W j)
  obtain ⟨g,h⟩ := Ideal.pi_quotient_surjective (I:=I)
    (fun _ _ n => coprime (d n)) (fun j => Ideal.Quotient.mk (I j) (C (f j)))
  refine ⟨g,funext fun j => ?_⟩
  have t : MvPolynomial.eval (W j) (g - C (f j)) = 0 :=
    RingHom.mem_ker.mp (Ideal.Quotient.eq.mp (h j))
  rw [map_sub,eval_C,sub_eq_zero] at t
  exact t

end
end EPI.Incidence.Coble.ProjectiveMarks
