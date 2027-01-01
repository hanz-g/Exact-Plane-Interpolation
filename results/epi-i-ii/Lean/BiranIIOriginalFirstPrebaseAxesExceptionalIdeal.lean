import BiranIIOriginalFirstPrebaseSelectedAxisMembership
import TauCeti.RingTheory.ReesAlgebra.AffineBlowup

/-! The principal exceptional ideal reads the same original (p_i,0), and
the τ-arm restricts to the actual denominator ratio open on either
original variable chart. No strict-transform saturation is assumed. -/
namespace BiranII.OriginalFirstPrebaseAxesExceptionalIdeal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalSurfaceAffineParameterOpen BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (i : ι)
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)
variable (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
variable (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
variable (hp : Set.range (p i) ⊆ Set.range v)

local notation "J" => (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))
local notation "ρ" => (originalSurfaceAffinePointCoeff
  (v := v) (p := p i) (π := π) (hp := hp) (hv := hv) (hpk := hbase i))


theorem actual_first_prebase_axis_exceptional_is_original_mark_kernel
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A) (a : Fin 2)
    (atOrigin : ρ (coord (MvPolynomial.X a)) = 0) :
    let x : Polynomial A := Polynomial.C (coord (MvPolynomial.X a))
    let hX : x ∈ J := actual_first_prebase_selected_axis_mem_center
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (hp := hp) coord a atOrigin
    let G := reesAlgebra.grade J
    let H := HomogeneousLocalization.Away G (reesAlgebra.monomialDegreeOne hX)
    let c : Polynomial A →+* H := algebraMap (Polynomial A) H
    (RingHom.ker (Polynomial.eval₂RingHom (AlgHom.toRingHom ρ) (0 : k))).map c =
      Ideal.span ({c x} : Set H) := by
  intro x hX G H c
  have hJ : J = RingHom.ker (Polynomial.eval₂RingHom (AlgHom.toRingHom ρ) (0 : k)) :=
    (actual_first_center_chart_ideal_readback (v := v) (π := π) (hv := hv)
      (p := p) (hbase := hbase) (i := i) (I := I) (avoid := avoid) (hI := hI) (hp := hp)).trans
      (actual_absolute_affine_tau_center (AlgHom.toRingHom ρ)).symm
  let L := Localization.Away x
  let H' := Ideal.affineBlowup J x L
  let e : H ≃ₐ[Polynomial A] H' := reesAlgebra.awayEquivAffineBlowup L hX
  have hmap : Ideal.map (algebraMap (Polynomial A) H') J =
      Ideal.span ({algebraMap (Polynomial A) H' x} : Set H') :=
    Ideal.map_algebraMap_affineBlowup (S := L) hX
  let f : H' →ₐ[Polynomial A] H := e.symm.toAlgHom
  have hCoeff (b : Polynomial A) : f (algebraMap (Polynomial A) H' b) = c b := by
    change f (algebraMap (Polynomial A) H' b) = algebraMap (Polynomial A) H b
    exact AlgHom.commutes f b
  have hc : f.toRingHom.comp (algebraMap (Polynomial A) H') = c :=
    RingHom.ext hCoeff
  have he : f (algebraMap (Polynomial A) H' x) = c x := hCoeff x
  have hh := congrArg (Ideal.map f.toRingHom) hmap
  rw [Ideal.map_map, hc, Ideal.map_span, Set.image_singleton] at hh
  change Ideal.map c J = Ideal.span ({f (algebraMap (Polynomial A) H' x)} : Set H) at hh
  rw [← hJ]
  exact hh.trans (congrArg (fun z : H => Ideal.span ({z} : Set H)) he)

end
end BiranII.OriginalFirstPrebaseAxesExceptionalIdeal
