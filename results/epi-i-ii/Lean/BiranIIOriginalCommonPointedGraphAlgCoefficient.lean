import BiranIIOriginalPointedCoordinateGraph

namespace BiranII.OriginalCommonPointedGraphAlgCoefficient
open BiranII.OriginalPointedCoordinateGraph
set_option autoImplicit false
noncomputable section
universe u
variable {k A R : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing R]

theorem actual_original_common_pointed_graph_alg_coefficient
    (β : Polynomial k →+* R) (r : R →+* k) (b : A →+* R)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A) (rho : A →ₐ[k] k) (dir : Fin 2 → k)
    (hComp : b.comp coord.toRingHom = β.comp (coordinateGraphRing dir))
    (hLabel : r.comp b = rho.toRingHom) :
    let _ : Algebra k R := (β.comp Polynomial.C).toAlgebra
    let t := β Polynomial.X
    ∃ b' : A →ₐ[k] R,
      b'.toRingHom = b ∧ r.comp b'.toRingHom = rho.toRingHom ∧
      ∀ j : Fin 2, b' (coord (MvPolynomial.X j)) = t * algebraMap k R (dir j) := by
  intro inst t
  let _ : Algebra k R := inst
  have hScalar (c : k) : b (algebraMap k A c) = algebraMap k R c := by
    have hc := congrArg (fun f : MvPolynomial (Fin 2) k →+* R =>
      f (MvPolynomial.C c)) hComp
    change b (coord (MvPolynomial.C c)) = β (coordinateGraphRing dir (MvPolynomial.C c)) at hc
    have hC : coord (MvPolynomial.C c) = algebraMap k A c := coord.commutes c
    have hG : coordinateGraphRing dir (MvPolynomial.C c) = Polynomial.C c :=
      MvPolynomial.aeval_C _ _
    rw [hC,hG] at hc
    exact hc
  let b' : A →ₐ[k] R := { b with commutes' := hScalar }
  refine ⟨b',rfl,hLabel,?_⟩
  intro j
  have h := congrArg (fun f : MvPolynomial (Fin 2) k →+* R =>
    f (MvPolynomial.X j)) hComp
  change b (coord (MvPolynomial.X j)) = β (coordinateGraphRing dir (MvPolynomial.X j)) at h
  rw [coordinate_graph_ring_X,map_mul,mul_comm] at h
  exact h

end
end BiranII.OriginalCommonPointedGraphAlgCoefficient
