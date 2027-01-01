import EPI.SeamNodeLocalTruncate

/-! An augmented map out of the formal disk is determined by the image of the parameter. A nilpotent value gives a unique such map. -/
namespace EPI.Incidence.Coble.NodeLocal
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {n : ℕ} {σ ψ : PowerSeries K →+* A} {h : A}

theorem trunc_remainder (f : PowerSeries K) (n : ℕ) :
    PowerSeries.X^n ∣ f - (PowerSeries.trunc n f : PowerSeries K) := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro i k
  rw [map_sub,PowerSeries.coeff_coe_trunc_of_lt k,sub_self]

theorem determined (l : σ.comp PowerSeries.C = ψ.comp PowerSeries.C)
    (t : σ PowerSeries.X = ψ PowerSeries.X) (k : IsNilpotent (σ PowerSeries.X)) : σ = ψ := by
  have a (p : Polynomial K) : σ p = ψ p := by
    induction p using Polynomial.induction_on' with
    | add p q b c => rw [Polynomial.coe_add,map_add,map_add,b,c]
    | monomial n b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_pow,
        Polynomial.coe_C,Polynomial.coe_X,map_mul,map_mul,map_pow,map_pow,t]
      exact congrArg (· * _) (DFunLike.congr_fun l b)
  obtain ⟨n,d⟩ := k
  ext f
  obtain ⟨w,r⟩ := trunc_remainder f n
  have b := congrArg σ (sub_eq_iff_eq_add.mp r)
  have c := congrArg ψ (sub_eq_iff_eq_add.mp r)
  rw [map_add,map_mul,map_pow,d,zero_mul,zero_add] at b
  rw [map_add,map_mul,map_pow,← t,d,zero_mul,zero_add] at c
  exact b.trans ((a _).trans c.symm)

theorem nil_value (l : Thick ρ al) (a : ρ h = 0) : IsNilpotent h := by
  obtain ⟨n,t⟩ := l.nil
  have b := Ideal.pow_mem_pow (RingHom.mem_ker.mpr a) n
  rw [t] at b
  exact ⟨n,Ideal.mem_bot.mp b⟩

theorem base_exists (l : Thick ρ al) (a : ρ h = 0) :
    ∃! σ : PowerSeries K →+* A, σ.comp PowerSeries.C = al ∧ σ PowerSeries.X = h := by
  obtain ⟨n,t⟩ := nil_value l a
  have e : h^(n+2) = 0 := by rw [pow_add,t,zero_mul]
  have w := substitute_spec al e
  exact ⟨_,w,fun _ g => determined (g.1.trans w.1.symm) (g.2.trans w.2.symm)
    (by rw [g.2];exact ⟨n,t⟩)⟩

end
end EPI.Incidence.Coble.NodeLocal
