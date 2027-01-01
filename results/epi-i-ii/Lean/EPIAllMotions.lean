import EPITangentMarks
import EPIReductionEquations

/-! Simultaneous velocities may be realized over a single affine base with
central equations indexed by the linear forms on the tangent space. -/
namespace EPI.Incidence.Coble.TangentBase
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open Transverse EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open PlaneBase BlowBase BlowCenter
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

structure Family (v : Ten → K × K) (R : Type u) [CommRing R] where
  b : Ten → R × R
  σ : R →+* K
  eval : Motion K → R →+* D K
  r : Form K → R
  distinct : Function.Injective v
  sep : Separated (coordinates b)
  atCentre : PlaneBase.change σ (coordinates b) = coordinates v
  atVector : ∀ w, PlaneBase.change (eval w) (coordinates b) = coordinates (movingSites v w)
  onCentre : ∀ w, (residue K).comp (eval w) = σ
  onto : Function.Surjective σ
  ker : RingHom.ker σ = Ideal.span (Set.range r)
  pair : ∀ w l, eval w (r l) = liftK K (l w) * DualNumber.eps

def simultaneous (e : Function.Injective v) : Family v (Ring K) where
  b := TangentBase.marks v
  σ := TangentBase.centre K
  eval := TangentBase.velocity
  r := generator K
  distinct := e
  sep := apart e
  atCentre := at_origin v
  atVector := at_vector v
  onCentre := centre_velocity
  onto := surjective
  ker := kernel
  pair := velocity_generator

end
end EPI.Incidence.Coble.TangentBase
