import EPI.PlaneBlowupClear

/-! A polynomial coordinate isomorphism for each of the two literal degree-zero Rees chart rings. Its inverse returns the strict equation after canceling exactly the specified exceptional power. -/
namespace EPI.Incidence.Coble.PlaneBlowup
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {i a : Fin 2} {m : ℕ} {P₀ : Bin A} {b : A}
open EPIOneMarkedRees.Overlap.Fractions HomogeneousLocalization

theorem numerator (p : K × K) (i : Fin 2) (y : NativeChart p i) :
    ∃ m, ∃ f : R K, f ∈ markedIdeal p ^ m ∧ radial p i ^ m * y = nativeCoeff p i f := by
  obtain ⟨m,f,q⟩ := chartFrac_exists_cleared p i y
  have k : radial p i ^ m * y = nativeCoeff p i f := by
    apply chartFrac_injective
    rw [map_mul,chartFrac_nativeCoeff,mul_comm]
    exact (congrArg (chartFrac p i y * ·) ((map_pow (chartFrac p i) (radial p i) m).trans
      (congrArg (· ^ m) (chartFrac_nativeCoeff p i (markedGenerator p i))))).trans q
  refine ⟨m,f,(nativeChart_contraction p i m f).mp ?_,k⟩
  rw [← k]
  apply Ideal.mul_mem_right
  have a := Ideal.pow_mem_pow (markedGenerator_mem p i) m
  have u := Ideal.mem_map_of_mem (nativeCoeff p i) a
  rw [map_pow] at u
  exact u

theorem native_onto (p : K × K) (i : Fin 2) : Function.Surjective (native p i) := by
  intro y
  obtain ⟨m,q,b,c⟩ := numerator p i y
  exact ⟨strict p i m q,cancel p i m ((native_factor i b).symm.trans c.symm)⟩

def polynomialChart (p : K × K) (i : Fin 2) : R K ≃+* NativeChart p i :=
  RingEquiv.ofBijective (native p i) ⟨native_inj p i,native_onto p i⟩

theorem original_map (p : K × K) (i : Fin 2) (q : R K) :
    (polynomialChart p i).symm (nativeCoeff p i q) = blow p i q :=
  (polynomialChart p i).symm_apply_eq.mpr (native_pull p i q).symm

theorem local_equation (i : Fin 2) (b : q ∈ markedIdeal p ^ m) (y : NativeChart p i) :
    radial p i ^ m * y = nativeCoeff p i q ↔
      (polynomialChart p i).symm y = strict p i m q := by
  rw [RingEquiv.symm_apply_eq,native_factor i b]
  exact ⟨cancel p i m,fun h => congrArg (radial p i ^ m * ·) h⟩

end
end EPI.Incidence.Coble.PlaneBlowup
