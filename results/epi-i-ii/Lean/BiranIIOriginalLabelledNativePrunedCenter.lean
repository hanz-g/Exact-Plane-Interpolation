import BiranIIOriginalFirstCenterChartRees
import BiranIIOriginalPrunedOriginCoordinateSpan
import BiranIIOriginalNativeTauTensorForwardCoefficient

/-! The native tensor comparison uses the center of this original affine
surface chart, with the very same labelled residue and its chosen denominator. -/
namespace BiranII.OriginalLabelledNativePrunedCenter
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalAbsoluteAffineTauCenter BiranII.OriginalPrunedOriginCoordinateSpan
open BiranII.OriginalPointedOriginQuotient BiranII.OriginalPointedOriginLocalizedKernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)
variable {ι : Type w} [Finite ι] (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ l, p l ≫ π = 𝟙 (Spec (CommRingCat.of k))) (i : ι)
variable (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
variable (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
variable (hp : Set.range (p i) ⊆ Set.range v)
variable (coord : MvPolynomial (Fin 2) k →ₐ[k] A) (d : A)

local notation "J" => (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))
local notation "lab" => (originalSurfaceAffinePointCoeff
  (v := v) (p := p i) (π := π) (hp := hp) (hv := hv) (hpk := hbase i))
local notation "D" => (Localization.Away d)
local notation "coeff" => (algebraMap A D)

include avoid hI in
theorem actual_original_labelled_native_pruned_center
    (hd : lab d = 1)
    (hk : RingHom.ker (selectedPrunedResidue lab d hd).toRingHom =
      (selectedOriginIdeal coord).map coeff)
    (atOrigin : ∀ b : Fin 2, lab (coord (MvPolynomial.X b)) = 0) :
    let _ : Algebra (MvPolynomial (Fin 2) k) D := (RingHom.comp coeff coord.toRingHom).toAlgebra
    Ideal.map (Polynomial.mapRingHom coeff) J =
      BiranII.OriginalNativeTauTensorEquiv.nativePrunedTauLocalizedCentre (k := k) d := by
  intro inst
  let _ : Algebra (MvPolynomial (Fin 2) k) D := inst
  let r : A →ₐ[k] k := lab
  let s : D →ₐ[k] k := selectedPrunedResidue r d hd
  let f : A →+* D := coeff
  let C : D →+* Polynomial D := Polynomial.C
  let P := MvPolynomial (Fin 2) k
  let t : Polynomial D := Polynomial.X
  let x : Fin 2 → D := fun a => f (coord (MvPolynomial.X a))
  have hChart : J = RingHom.ker (Polynomial.eval₂RingHom r.toRingHom (0 : k)) :=
    (actual_first_center_chart_ideal_readback
      (v := v) (π := π) (hv := hv) (p := p) (hbase := hbase) (i := i)
      (I := I) (avoid := avoid) (hI := hI) (hp := hp)).trans
        (actual_absolute_affine_tau_center r.toRingHom).symm
  have hLabel : s.toRingHom.comp f = r.toRingHom :=
    RingHom.ext (selected_pruned_residue_original r d hd)
  have hAxes : RingHom.ker s.toRingHom = Ideal.span (Set.range x) :=
    actual_pruned_origin_ker_eq_coordinate_span coord r d hd hk
  have hMap : Ideal.map (Polynomial.mapRingHom f) J =
      RingHom.ker (Polynomial.eval₂RingHom s.toRingHom (0 : k)) :=
    (congrArg (Ideal.map (Polynomial.mapRingHom f)) hChart).trans
      (actual_absolute_affine_tau_center_map_of_selected_axes
        r.toRingHom s.toRingHom f (fun a => coord (MvPolynomial.X a))
        hLabel atOrigin hAxes)
  have hSet : C '' Set.range x = Set.range (fun a => C (x a)) := by
    ext z
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, hz⟩
      exact ⟨a, hz⟩
    · rintro ⟨a, rfl⟩
      exact ⟨x a, ⟨a, rfl⟩, rfl⟩
  have hLiftAxis : (RingHom.ker s.toRingHom).map C =
      Ideal.span (Set.range (fun a => C (x a))) :=
    (congrArg (Ideal.map C) hAxes).trans
      ((Ideal.map_span C _).trans (congrArg Ideal.span hSet))
  have hCut : Ideal.map (Polynomial.mapRingHom f) J =
      Ideal.span (Set.range (fun a => C (x a))) ⊔ Ideal.span ({t} : Set (Polynomial D)) :=
    hMap.trans ((actual_absolute_affine_tau_center s.toRingHom).trans
      (congrArg (fun a => a ⊔ Ideal.span ({t} : Set (Polynomial D))) hLiftAxis))
  change Ideal.map (Polynomial.mapRingHom f) J =
    Ideal.span (Set.range fun a : Fin 2 => C (algebraMap P D (MvPolynomial.X a))) ⊔
      Ideal.span ({t} : Set (Polynomial D))
  exact hCut

end
end BiranII.OriginalLabelledNativePrunedCenter
