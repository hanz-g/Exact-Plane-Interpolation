import EPI.SeamBlowCenterResult
import TauCeti.AlgebraicGeometry.Blowup.EtaleCoordinates

/-! Translate the ordinary coordinate centre by the moving section using exactly the shift of the jet formulas. -/
namespace EPI.Incidence.Coble.RadialChart
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open TauCeti.AlgebraicGeometry
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {i k : Fin 2} {j l : Ten}
def shift (w : Fin 2 → R) : Polys R ≃+* Polys R :=
  RingEquiv.ofRingHom (atPoint w) (atPoint (-w))
    (by ext <;> simp [atPoint_C,atPoint_X])
    (by ext <;> simp [atPoint_C,atPoint_X])

def move (w : Fin 2 → R) : SpecOf (Polys R) ≅ SpecOf (Polys R) :=
  Copies.specIso (shift w)

theorem center_X (w : Fin 2 → R) (i : Fin 2) :
    atPoint (-w) (X i) = delta w i := by
  rw [atPoint_X,Pi.neg_apply,map_neg,delta,sub_eq_add_neg]

def origin (R : Type u) [CommRing R] : Ideal (Polys R) :=
  Ideal.span ((MvPolynomial.X : Fin 2 → Polys R) '' Set.univ)

theorem move_ideal (w : Fin 2 → R) :
    (origin R).map (atPoint (-w)) = generators w := by
  rw [origin,Set.image_univ,Ideal.map_span,← Set.range_comp,
    show ⇑(atPoint (-w)) ∘ MvPolynomial.X = delta w from funext (center_X w)]
  rfl

theorem move_sheaf (w : Fin 2 → R) :
    (sheaf (origin R)).comap (move w).inv = sheaf (generators w) := by
  change (sheaf (origin R)).comap (Spec.map (CommRingCat.ofHom (atPoint (-w)))) = _
  rw [pull_spec,move_ideal]

end
end EPI.Incidence.Coble.RadialChart
