import EPIPlaneComposition
import EPIMovingCentreSeparation
import EPIFlatFibre

/-! Choose the central inclusion and all coefficients via the actual fibre square. -/
namespace EPI.Incidence.Coble.TangentBase
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open Transverse EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open PlaneBase BlowBase BlowCenter EPI.ExtRow.Thickening
open EPI.Incidence.Coble.Copies (SpecOf)
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {R K : Type u} [CommRing R] [CommRing K] {v : Ten → K × K}
  {b : Ten → R × R} {σ : R →+* K}

structure Reduction (b : Ten → R × R) (σ : R →+* K) (v : Ten → K × K) where
  i : Surface (coordinates v) ⟶ Surface (coordinates b)
  square : IsPullback i (BlowCenter.family (coordinates v))
    (BlowCenter.family (coordinates b)) (ofRing σ)
  plane : down (coordinates v) ≫ planeMap σ = i ≫ down (coordinates b)

theorem reduce_to (d : Separated (coordinates b))
    (a : PlaneBase.change σ (coordinates b) = coordinates v) :
    Nonempty (Reduction b σ v) := by
  obtain ⟨_,i,x,y,_⟩ := BlowBase.fiber σ d a
  exact ⟨⟨i,x,y.w⟩⟩

theorem Reduction.closed (A : Reduction b σ v) (s : Function.Surjective σ) :
    IsClosedImmersion A.i := fibre_closed _ (CommRingCat.ofHom σ) A.square s

def parameters {ι : Type u} (b : Ten → R × R) (r : ι → R) (l : ι) :
    Γ(Surface (coordinates b),⊤) :=
  baseScalar (BlowCenter.family (coordinates b)) (r l)

theorem Reduction.generated (A : Reduction b σ v) (s : Function.Surjective σ)
    {ι : Type u} {r : ι → R} (h : RingHom.ker σ = Ideal.span (Set.range r)) :
    A.i.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range (parameters b r))) := by
  have a := fibre_ideal _ (CommRingCat.ofHom σ) A.square s
  rw [CommRingCat.hom_ofHom,h,Ideal.map_span,← Set.range_comp] at a
  exact a

end
end EPI.Incidence.Coble.TangentBase
