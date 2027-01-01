import EPI.SeamReesChangeTriangular

/-! The parameter and any equation with nonzero special reduction form a regular pair on a polynomial chart. -/
namespace EPI.Incidence.Coble.ReesChange
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

variable {ι : Type*} {J D F₀ : MvPolynomial ι (PowerSeries K)}

theorem parameter_iff (J : MvPolynomial ι (PowerSeries K)) :
    C PowerSeries.X ∣ J ↔ MvPolynomial.map PowerSeries.constantCoeff J = 0 :=
  by rw [C_dvd_iff_map_hom_eq_zero PowerSeries.constantCoeff PowerSeries.X
      (fun _ => PowerSeries.X_dvd_iff.symm)]

theorem parameter_regular (d : MvPolynomial.map PowerSeries.constantCoeff J ≠ 0) :
    Sequence J (C PowerSeries.X) := by
  have b : (C PowerSeries.X : MvPolynomial ι (PowerSeries K)) ≠ 0 := by
    exact C_ne_zero.mpr PowerSeries.X_ne_zero
  constructor
  · exact fun x e => (mul_eq_zero.mp e).resolve_left b
  intro a r
  rw [parameter_iff,map_mul] at r
  exact (parameter_iff _).mpr ((mul_eq_zero.mp r).resolve_left d)

theorem extract (k : MvPolynomial.map PowerSeries.constantCoeff F₀ =
    MvPolynomial.map PowerSeries.constantCoeff D * MvPolynomial.map PowerSeries.constantCoeff J) :
    ∃! b, F₀ = D*J + b*C PowerSeries.X := by
  have r : C PowerSeries.X ∣ F₀-D*J := by
    rw [parameter_iff,map_sub,map_mul,k,sub_self]
  obtain ⟨b,p⟩ := r
  rw [mul_comm (C PowerSeries.X) b] at p
  have t : F₀ = D*J + b*C PowerSeries.X := by rw [← p,add_comm,sub_add_cancel]
  refine ⟨b,t,fun c e => ?_⟩
  exact mul_right_cancel₀ (C_ne_zero.mpr PowerSeries.X_ne_zero)
    (add_left_cancel (e.symm.trans t))

end
end EPI.Incidence.Coble.ReesChange
