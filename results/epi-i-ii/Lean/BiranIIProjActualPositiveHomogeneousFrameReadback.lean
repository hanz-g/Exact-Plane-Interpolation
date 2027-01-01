import EPIThinProjTwistLocalFrame
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen

/-! Fixed native homogeneous positive frame evaluation. The original
Away element r/f^n times its actual degree-one twisting frame equals the
actual toTwistingSheaf section, by separately typed localization values. -/
namespace BiranII.ProjActualPositiveHomogeneousFrameReadback
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]

theorem actual_native_positive_homogeneous_frame_readback
    (G : ℕ → σ) [GradedRing G] {f : A} (hf : f ∈ G 1) (n : ℕ) (s : G n) :
    let U := Proj.basicOpen G f
    let hs : s.val ∈ G (n • (1 : ℕ)) := by
      simpa only [Nat.nsmul_eq_mul, Nat.mul_one] using s.property
    Proj.toTwistingSheaf G (rfl : (n : ℤ) = (n : ℤ)) U s =
      Proj.awayToSection G f (Away.mk G hf n s.val hs) •
        Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) f hf U le_rfl := by
  intro U hs
  let a := Proj.awayToSection G f (Away.mk G hf n s.val hs)
  let e := Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) f hf U le_rfl
  apply Proj.twistingSheaf.ext
  intro x
  let _ := x.val.isPrime
  let d : Ideal.primeCompl x.val.asHomogeneousIdeal.toIdeal (hp := x.val.isPrime) :=
    ⟨f ^ n, fun h => x.property (x.val.isPrime.mem_of_pow_mem n h)⟩
  have hL : (Proj.toTwistingSheaf G (rfl : (n : ℤ) = (n : ℤ)) U s).val x =
      Localization.mk s.val 1 :=
    Proj.toTwistingSheaf_apply_apply (𝒜 := G) (rfl : (n : ℤ) = (n : ℤ)) U s x
  have hA : (a.val x).val = Localization.mk s.val d :=
    Proj.val_awayToSection_mk_apply (𝒜 := G) hf n s.val hs x
  have hnn : (-(n : ℤ)).toNat = 0 := Int.toNat_of_nonpos (by omega)
  let d' : Ideal.primeCompl x.val.asHomogeneousIdeal.toIdeal (hp := x.val.isPrime) :=
    ⟨f ^ (-(n : ℤ)).toNat, fun h =>
      x.property (x.val.isPrime.mem_of_pow_mem (-(n : ℤ)).toNat h)⟩
  have hd' : d' = 1 := by
    apply Subtype.ext
    change f ^ (-(n : ℤ)).toNat = 1
    rw [hnn, pow_zero]
  have hE : e.val x = Localization.mk (f ^ n) 1 := by
    calc
      e.val x = Localization.mk (f ^ (n : ℤ).toNat) d' :=
        Proj.twistingSheaf.epiThinChartGenerator_apply (n : ℤ) f hf U le_rfl x
      _ = Localization.mk (f ^ n) 1 := by rw [Int.toNat_natCast, hd']
  change (Proj.toTwistingSheaf G (rfl : (n : ℤ) = (n : ℤ)) U s).val x = (a • e).val x
  calc
    _ = Localization.mk s.val 1 := hL
    _ = Localization.mk s.val d * Localization.mk (f ^ n) 1 := by
      rw [Localization.mk_mul]
      apply Localization.mk_eq_mk_iff.mpr
      apply Localization.r_of_eq
      change (f ^ n * 1) * s.val = 1 * (s.val * f ^ n)
      simp only [mul_one, mul_comm]
    _ = _ := ((Proj.twistingSheaf.smul_apply a e x).trans
      (congrArg₂ (· * ·) hA hE)).symm

end
end BiranII.ProjActualPositiveHomogeneousFrameReadback
