import EPIAffineFibreParameter
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! Base change of a square-zero parameter with annihilator generated
by itself. This applies to any flat family, including non-affine total
spaces. -/
namespace EPI.ExtRow.Thickening
open AlgebraicGeometry CategoryTheory TensorProduct
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

theorem ann_of_flat {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Flat) (t : R)
    (ht : Function.Exact (t * ·) (t * ·)) (x : S) (hx : f t * x = 0) :
    ∃ y : S, f t * y = x := by
  let _ := f.toAlgebra
  have h : Module.Flat R S := hf
  let m : R →ₗ[R] R := LinearMap.mulLeft R t
  let j := TensorProduct.lid R S
  let p := m.rTensor S
  have e : Function.Exact p p :=
    Module.Flat.rTensor_exact S (f := m) (g := m) ht
  have w (a : S) : j (p (j.symm a)) = f t * a := by
    change j (m.rTensor S (1 ⊗ₜ[R] a)) = _
    rw [LinearMap.rTensor_tmul]
    change f (t * 1) * a = _
    rw [mul_one]
  have k : p (j.symm x) = 0 := j.injective (((w x).trans hx).trans (map_zero j).symm)
  obtain ⟨b,hb⟩ := (e _).mp k
  exact ⟨j b, (w (j b)).symm.trans
    (by rw [j.symm_apply_apply,hb,j.apply_symm_apply])⟩

variable {X Y : Scheme.{u}} (i : Y ⟶ X) (t : Γ(X,⊤))

theorem fibre_ker [IsClosedImmersion i]
    (h : i.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})) :
    i.appTop t = 0 ∧ ∀ (U : X.Opens), IsAffineOpen U → ∀ x : Γ(X,U), i.app U x = 0 →
      ∃ y : Γ(X,U), paramAt t U * y = x := by
  constructor
  · exact (Scheme.IdealSheafData.ofIdealTop_le_ker_iff i (Ideal.span {t})).mp h.ge
      (Ideal.subset_span (Set.mem_singleton t))
  intro U hu x hx
  have hr : x ∈ i.ker.ideal ⟨U,hu⟩ := by
    rw [Scheme.Hom.ker_apply]
    exact hx
  rw [h,Scheme.IdealSheafData.ofIdealTop_ideal,Ideal.map_span,Set.image_singleton,
    Ideal.mem_span_singleton] at hr
  obtain ⟨y,hy⟩ := hr
  exact ⟨y,hy.symm⟩

end
end EPI.ExtRow.Thickening
