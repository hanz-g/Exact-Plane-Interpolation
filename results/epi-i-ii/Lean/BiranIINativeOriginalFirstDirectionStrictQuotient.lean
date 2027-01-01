import BiranIINativeOriginalFirstDirectionMark

/-! The native weighted coefficient of an arbitrary original local
equation vanishes in the actual direction's affine fat quotient
exactly when the strict polynomial equation has the same order. -/
namespace BiranII.NativeOriginalFirstDirectionStrictQuotient
open AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees EPI.Incidence.Coble.PlaneBlowup MvPolynomial
open BiranII.NativeOriginalFirstDirectionMark
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- A rigid proof-level name for the literal quotient map vanishing.
It is defined on fixed arbitrary commutative rings before using the
actual homogeneous localization, so no native quotient carrier has to
be reconstructed by elaboration of the comparison theorem. -/
def nativeRingJetZero {S K : Type u} [CommRing S] [CommRing K]
    (ρ : S →+* K) (n : ℕ) (y : S) : Prop :=
  let J : Ideal S := (RingHom.ker ρ)^n
  let q : S →+* (S ⧸ J) := Ideal.Quotient.mk J
  q y = 0

private theorem strict_quotient_equiv
    {R S K : Type u} [CommRing R] [CommRing S] [CommRing K]
    (e : R ≃+* S) (v : R →+* K) (ρ : S →+* K)
    (hρ : ρ = v.comp e.symm.toRingHom) (I : Ideal R)
    (hI : RingHom.ker v = I) (n : ℕ) (y : S) :
    nativeRingJetZero ρ n y ↔ e.symm y ∈ I ^ n := by
  subst ρ
  change Ideal.Quotient.mk ((RingHom.ker (v.comp e.symm.toRingHom))^n) y = 0 ↔
    e.symm y ∈ I ^ n
  have hK : RingHom.ker (v.comp e.symm.toRingHom) = I.map e.toRingHom := by
    calc
      _ = (RingHom.ker v).comap e.symm.toRingHom :=
        (RingHom.comap_ker v e.symm.toRingHom).symm
      _ = I.comap e.symm.toRingHom := congrArg (fun J : Ideal R => J.comap e.symm.toRingHom) hI
      _ = _ := Ideal.comap_symm e
  rw [Ideal.Quotient.eq_zero_iff_mem,hK,← Ideal.map_pow]
  exact (Ideal.symm_apply_mem_of_equiv_iff (f := e) (I := I^n)).symm

def directionJetZero {k : Type u} [Field k] (p : k × k) (i : Fin 2) (t : k)
    (n : ℕ) (y : NativeChart p i) : Prop :=
  nativeRingJetZero (directionEval p i t) n y

theorem actual_original_direction_jet_zero_iff
    (k : Type u) [Field k] (p : k × k) (i : Fin 2) (t : k)
    (n : ℕ) (y : NativeChart p i) :
    directionJetZero p i t n y ↔
      (EPI.Incidence.Coble.PlaneBlowup.polynomialChart (K := k) p i).symm y ∈ markedIdeal (0,t) ^ n := by
  let E : EPIOneMarkedRees.R k ≃+* NativeChart p i :=
    EPI.Incidence.Coble.PlaneBlowup.polynomialChart (K := k) p i
  let v : EPIOneMarkedRees.R k →+* k := MvPolynomial.eval (markCoordinate (0,t))
  let ρ : NativeChart p i →+* k := directionEval p i t
  have hρ : ρ = v.comp E.symm.toRingHom := rfl
  have hEvalKer : RingHom.ker v = markedIdeal (0,t) := by
    change RingHom.ker (MvPolynomial.eval (markCoordinate ((0 : k),t))) =
      markedIdeal (0,t)
    apply SetLike.ext
    intro z
    exact RingHom.mem_ker.trans (EPI.MarkedCenter.vanishes (0,t) z).symm
  change nativeRingJetZero ρ n y ↔ E.symm y ∈ markedIdeal (0,t)^n
  exact @strict_quotient_equiv (EPIOneMarkedRees.R k) (NativeChart p i) k
    inferInstance inferInstance inferInstance E v ρ hρ (markedIdeal (0,t)) hEvalKer n y

theorem actual_original_first_direction_strict_quotient
    (k : Type u) [Field k] (p : k × k) (i : Fin 2) (t : k)
    (ℓ n : ℕ) (f : EPIOneMarkedRees.R k) (hOrder : f ∈ markedIdeal p ^ ℓ) :
      (∃ y : NativeChart p i, radial p i ^ ℓ * y = nativeCoeff p i f) ∧
      ∀ y : NativeChart p i, radial p i ^ ℓ * y = nativeCoeff p i f →
        (directionJetZero p i t n y ↔ strict p i ℓ f ∈ markedIdeal (0,t) ^ n) := by
  refine ⟨⟨native p i (strict p i ℓ f),(native_factor i hOrder).symm⟩,?_⟩
  intro y hy
  have hStrict : (EPI.Incidence.Coble.PlaneBlowup.polynomialChart (K := k) p i).symm y = strict p i ℓ f :=
    (local_equation i hOrder y).mp hy
  have hJet := actual_original_direction_jet_zero_iff k p i t n y
  exact hJet.trans (by rw [hStrict])

end
end BiranII.NativeOriginalFirstDirectionStrictQuotient
