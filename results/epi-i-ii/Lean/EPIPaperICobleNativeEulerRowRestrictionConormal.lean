import EPIPaperICobleNativeEulerRowLiftConormal

/-! Conormal equality of an actual Euler pencil is preserved by the
genuine native coefficient restriction and any literal lifts of
its transported normalization coefficients. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
set_option autoImplicit false
universe u w
variable {A : Type u} {B : Type w} [CommRing A] [CommRing B]
private def coeff {D : Type*} [CommRing D] (b : Bool) (i : Fin 2) (a c δ : D) : D×D :=
  (if b then if i=0 then δ*a else a else if i=0 then a else δ*a,
    if b then if i=0 then -1-δ*c else -c else if i=0 then -c else 1-δ*c)

private theorem coeff_map {D E : Type*} [CommRing D] [CommRing E] (φ : D →+* E)
    (b : Bool) (i : Fin 2) (a c δ : D) :
    (φ (coeff b i a c δ).1,φ (coeff b i a c δ).2) = coeff b i (φ a) (φ c) (φ δ) := by
  cases b <;> fin_cases i <;> simp [coeff]

theorem actual_native_Euler_row_lift_conormal_under_restriction
    (I : Ideal A) (J : Ideal B) (ρ : A →+* B) (φ : A ⧸ I →+* B ⧸ J)
    (hφ : ∀ z : A, φ (Ideal.Quotient.mk I z)=Ideal.Quotient.mk J (ρ z))
    (b : Bool) (i : Fin 2) (t s α β : A) (a c δ : A ⧸ I)
    (a' c' δ' : B) (ht : ρ t∈J) (hs : ρ s∈J)
    (hα : Ideal.Quotient.mk I α=(coeff b i a c δ).1)
    (hβ : Ideal.Quotient.mk I β=(coeff b i a c δ).2)
    (ha : Ideal.Quotient.mk J a'=φ a) (hc : Ideal.Quotient.mk J c'=φ c)
    (hδ : Ideal.Quotient.mk J δ'=φ δ) :
    ρ (α*s+β*t)-nativeEulerNormalizedPencilRow b i (ρ t) (ρ s) a' c' δ'∈J^2 := by
  let q := Ideal.Quotient.mk J
  have hC : (φ (coeff b i a c δ).1,φ (coeff b i a c δ).2) =
      coeff b i (q a') (q c') (q δ') :=
    (coeff_map φ b i a c δ).trans
      ((congrArg (fun x => coeff b i x (φ c) (φ δ)) ha.symm).trans
        ((congrArg (fun x => coeff b i (q a') x (φ δ)) hc.symm).trans
          (congrArg (fun x => coeff b i (q a') (q c') x) hδ.symm)))
  have hL : q (ρ α)=(coeff b i (q a') (q c') (q δ')).1 :=
    (hφ α).symm.trans ((congrArg φ hα).trans (congrArg Prod.fst hC))
  have hR : q (ρ β)=(coeff b i (q a') (q c') (q δ')).2 :=
    (hφ β).symm.trans ((congrArg φ hβ).trans (congrArg Prod.snd hC))
  have h := actual_native_Euler_row_lifts_pencil_conormal J b i (ρ t) (ρ s) a' c' δ'
    (ρ α) (ρ β) ht hs hL hR
  rw [map_add,map_mul,map_mul]
  exact h

theorem actual_native_Euler_pencil_conormal_replacement
    (J : Ideal B) (b : Bool) (i : Fin 2) (t s a c δ g : B)
    (h : (a*s-c*t)-g∈J^2) :
    nativeEulerNormalizedPencilRow b i t s a c δ-nativeEulerNormalizedPencilRow b i t g 1 0 δ∈J^2 := by
  cases b <;> fin_cases i
  · simpa [nativeEulerNormalizedPencilRow] using h
  · have he : nativeEulerNormalizedPencilRow false 1 t s a c δ-
        nativeEulerNormalizedPencilRow false 1 t g 1 0 δ = δ*((a*s-c*t)-g) := by
      simp [nativeEulerNormalizedPencilRow]
      ring
    exact (congrArg (fun z => z∈J^2) he).mpr ((J^2).mul_mem_left δ h)
  · have he : nativeEulerNormalizedPencilRow true 0 t s a c δ-
        nativeEulerNormalizedPencilRow true 0 t g 1 0 δ = δ*((a*s-c*t)-g) := by
      simp [nativeEulerNormalizedPencilRow]
      ring
    exact (congrArg (fun z => z∈J^2) he).mpr ((J^2).mul_mem_left δ h)
  · simpa [nativeEulerNormalizedPencilRow] using h
end EPIPaperI.CobleSecondBlowupChart
