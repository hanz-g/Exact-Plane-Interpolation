import EPINativeClosedSubschemeTransport
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.RingTheory.Localization.Away.Basic

/-! Leaving the regular pivot nonzero in the actual thick crossing
cuts out the opposing axis as scheme-theoretic image. Both kernel
formulas are on the same original affine source. -/
namespace BiranII.OriginalFirstPrincipalOpenSchemeImage
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem off_pivot_kernel_exact
    {H : Type u} [CommRing H] (D : Ideal H) (a b : H)
    (hD : D = Ideal.span ({a} : Set H) ⊓ Ideal.span ({b} : Set H))
    (hreg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({b} : Set H)) a)) :
    let q : H →+* H ⧸ D := Ideal.Quotient.mk D
    let L := Localization.Away (q a)
    RingHom.ker ((algebraMap (H ⧸ D) L).comp q) = Ideal.span ({b} : Set H) := by
  intro q L
  let B : Ideal H := Ideal.span ({b} : Set H)
  let r : H →+* H ⧸ B := Ideal.Quotient.mk B
  have dB : D ≤ B := hD.le.trans inf_le_right
  ext z
  constructor
  · intro hz
    have hzero : algebraMap (H ⧸ D) L (q z) = 0 := RingHom.mem_ker.mp hz
    obtain ⟨m, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (q a)) L (q z)).mp hzero
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff (m : H ⧸ D) (q a)).mp m.property
    have hzD : q (a ^ n * z) = 0 := by
      rw [map_mul, map_pow, hn]
      exact hm
    have hzB : a ^ n * z ∈ B := dB (Ideal.Quotient.eq_zero_iff_mem.mp hzD)
    have hp : (r a) ^ n * r z = (r a) ^ n * 0 := by
      rw [mul_zero, ← map_pow, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hzB
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((IsLeftRegular.pow n hreg) hp)
  · intro hz
    have hp : a * z ∈ D := by
      rw [hD]
      exact ⟨mul_comm z a ▸ (Ideal.span ({a} : Set H)).mul_mem_left z
        (Ideal.mem_span_singleton_self a), B.mul_mem_left a hz⟩
    have hp₀ : q a * q z = 0 := (map_mul q a z).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
    apply RingHom.mem_ker.mpr
    exact (IsLocalization.map_eq_zero_iff (Submonoid.powers (q a)) L (q z)).mpr
      ⟨⟨q a, (Submonoid.mem_powers_iff (q a) (q a)).mpr ⟨1, pow_one _⟩⟩, hp₀⟩

theorem off_pivot_scheme_image_kernel_exact
    {H : Type u} [CommRing H] (D : Ideal H) (a b : H)
    (hD : D = Ideal.span ({a} : Set H) ⊓ Ideal.span ({b} : Set H))
    (hreg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({b} : Set H)) a)) :
    let q : H →+* H ⧸ D := Ideal.Quotient.mk D
    let L := Localization.Away (q a)
    let j := Spec.map (CommRingCat.ofHom ((algebraMap (H ⧸ D) L).comp q))
    let β := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({b} : Set H))))
    j.ker = β.ker := by
  intro q L j β
  let f : CommRingCat.of H ⟶ CommRingCat.of L := CommRingCat.ofHom ((algebraMap (H ⧸ D) L).comp q)
  let B : Ideal H := Ideal.span ({b} : Set H)
  let g : CommRingCat.of H ⟶ CommRingCat.of (H ⧸ B) := CommRingCat.ofHom (Ideal.Quotient.mk B)
  have hK : RingHom.ker f.hom = RingHom.ker g.hom := by
    change RingHom.ker ((algebraMap (H ⧸ D) L).comp q) = RingHom.ker (Ideal.Quotient.mk B)
    exact (off_pivot_kernel_exact D a b hD hreg).trans (Ideal.mk_ker (I := B)).symm
  change (Spec.map f).ker = (Spec.map g).ker
  rw [Scheme.ker_of_isAffine (Spec.map f), Scheme.ker_of_isAffine (Spec.map g),
    EPI.NativeClosedSubschemeTransport.spec_top_kernel_comap f, EPI.NativeClosedSubschemeTransport.spec_top_kernel_comap g, hK]

end
end BiranII.OriginalFirstPrincipalOpenSchemeImage
