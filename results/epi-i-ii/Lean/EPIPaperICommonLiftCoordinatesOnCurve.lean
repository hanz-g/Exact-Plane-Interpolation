import EPIPaperICommonLiftVanishScalar

/-! The polynomial map on any part of the reference open factors through the coordinate ring of the actual divisor. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {d : ℕ}


open Copies (SpecOf)
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
open RadialChart (radius restrictRing RingOf)

open BlowBase EPI.ActualNormalConnecting
open Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open EPI.PolynomialJet
attribute [local instance] Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)
  {b : Ten → R × R} (σ : R →+* K) (τ : K →+* R) (u : σ.comp τ = RingHom.id K)

variable (h : Separated (coordinates b))
  (g : Surface (coordinates v) ⟶ Surface (coordinates b))
  (p : down (coordinates v) ≫ planeMap σ = g ≫ down (coordinates b))
  {a : Div} (k : strict v a ≅ (pullback g).obj (strict b a))
  (y : k.hom ≫ (pullback g).map (forget b a) =
    forget v a ≫ (raisedIso σ g p a.1.toNat).inv)
  {U : (Surface (coordinates b)).Opens}
  (q : U ≤ down (coordinates b) ⁻¹ᵁ face R 0)
  (t : U ≤ down (coordinates b) ⁻¹ᵁ outside (coordinates b))
  {Z : Scheme.{u}} (j : Z ⟶ Surface (coordinates v)) {V : Z.Opens}
  (l : V ≤ (j ≫ g) ⁻¹ᵁ U)


def restricted_plane {Y : Scheme.{u}} (n : Y ⟶ Surface (coordinates b))
    {O : Y.Opens} (r : O ≤ n ⁻¹ᵁ U) : Bin K →+* Γ(Y,O) :=
  ((atOpen n r).comp (affineRing (down (coordinates b)) q)).comp (MvPolynomial.map τ)

variable {S : Type u} [CommRing S] {f : Bin K} (χ : Bin K →+* S)

def quotient_read (e : χ f = 0) : Coord f →+* S :=
  Ideal.Quotient.lift _ χ (by
    intro r m
    obtain ⟨x,rfl⟩ := Ideal.mem_span_singleton.mp m
    rw [map_mul,e,zero_mul])

theorem quotient_read_res (e : χ f = 0) (r : Bin K) :
    quotient_read χ e (res f r) = χ r := rfl

include u y h t in
theorem reference_zero (C : Realized K (strict v a)) [IsIntegral (Surface (coordinates v))]
    {V₀ : C.ideal.subscheme.Opens} (l : V₀ ≤ (C.through g) ⁻¹ᵁ U) (e : (planeEquiv i a C.section₀).val = f) :
    restricted_plane τ q (C.through g) l f = 0 := by
  rw [← e]
  refine (read_plane i σ τ u h g p k y q t C.ideal.subschemeι l C.section₀).symm.trans ?_
  rw [own_zero]
  apply ((reference h g k q t C.ideal.subschemeι l).read_eq _ _).mpr
  rw [zero_smul]
  exact _root_.map_zero (((pullback C.ideal.subschemeι).obj (strict v a)).presheaf.map
    V₀.leTop.op).hom

end
end EPI.Incidence.Coble.TwoWeights.Lift
