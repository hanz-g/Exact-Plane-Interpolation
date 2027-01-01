import BiranIIOriginalFirstReesGraphTauLift

/-! Ratio readback in the physical tau chart of the original first center.
A proof of the original coefficient identity, not a newly chosen slope,
instantiates this theorem for a mark in the manuscript. -/
namespace BiranII.OriginalFirstGraphTauRatios
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalFirstReesGraphTauLift reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {k A R : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing R] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y) (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Jb" => (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))
local notation "G" => (grade Jb)
local notation "tau" => (Polynomial.X : Polynomial A)
local notation "H" hx:arg => (HomogeneousLocalization.Away G (monomialDegreeOne hx))
local notation "L" => (Localization.Away tau)

def originalFirstGraphTauRatio (hx : tau ∈ Jb) (a : Polynomial A) (ha : a ∈ Jb) : H hx :=
  HomogeneousLocalization.Away.mk G (monomialDegreeOne_mem_grade hx) 1
    (monomialDegreeOne ha) (by simpa using monomialDegreeOne_mem_grade ha)

local notation "rat" => (originalFirstGraphTauRatio (v := v) (π := π) (hv := hv) (I := I))
local notation "graph" => (originalFirstGraphTauRingLift (v := v) (π := π) (hv := hv) (I := I))

theorem actual_original_first_graph_tau_ratio_product (g : Polynomial A →+* R)
    (hx : tau ∈ Jb) (hJ : (Jb).map g = Ideal.span ({g tau} : Set R))
    (hreg : IsLeftRegular (g tau)) (a : Polynomial A) (ha : a ∈ Jb) :
    let _ : Algebra (Polynomial A) R := g.toAlgebra
    g tau * graph g hx hJ hreg (rat hx a ha) = g a := by
  let _ : Algebra (Polynomial A) R := g.toAlgebra
  have hle : (Jb).map (algebraMap (Polynomial A) R) ≤
      Ideal.span ({(algebraMap (Polynomial A) R) tau} : Set R) := by
    change (Jb).map g ≤ Ideal.span ({g tau} : Set R)
    exact hJ.le
  have hregular : IsLeftRegular ((algebraMap (Polynomial A) R) tau) := hreg
  let E : H hx ≃ₐ[Polynomial A] (Jb).affineBlowup tau L := awayEquivAffineBlowup L hx
  let F : (Jb).affineBlowup tau L →ₐ[Polynomial A] R :=
    Ideal.affineBlowupLift Jb tau L hle hregular
  let x : (Jb).affineBlowup tau L :=
    ⟨TauCeti.Localization.divBy a tau, Ideal.divBy_mem_affineBlowup ha⟩
  have he : E (rat hx a ha) = x :=
    awayEquivAffineBlowup_apply_mk_monomialDegreeOne L hx ha
  have hf : g tau * F x = g a :=
    Ideal.algebraMap_mul_algHom_divBy F ha
  change g tau * F (E (rat hx a ha)) = g a
  rw [he]
  exact hf

theorem actual_original_first_graph_tau_ratio_of_coefficient (g : Polynomial A →+* R)
    (hx : tau ∈ Jb) (hJ : (Jb).map g = Ideal.span ({g tau} : Set R))
    (hreg : IsLeftRegular (g tau)) (a : Polynomial A) (ha : a ∈ Jb)
    (q : R) (hq : g a = g tau * q) :
    let _ : Algebra (Polynomial A) R := g.toAlgebra
    graph g hx hJ hreg (rat hx a ha) = q := by
  let _ : Algebra (Polynomial A) R := g.toAlgebra
  exact hreg ((actual_original_first_graph_tau_ratio_product (v := v) (π := π)
    (hv := hv) (I := I) g hx hJ hreg a ha).trans hq)

end
end BiranII.OriginalFirstGraphTauRatios
