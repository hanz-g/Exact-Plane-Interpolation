import EPIPaperICobleNativeLinearRowConormalScale

/-! For any actual native lifts of a normalized Euler coefficient row,
the conormal class is the literal pencil row. This relates arbitrary
chosen nonzero native indices to the physical finite/reciprocal
coframe equations already proved on the same common affine. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
set_option autoImplicit false
universe u
variable {A : Type u} [CommRing A]
private def rowCoeffs (b : Bool) (i : Fin 2) (a c δ : A) : A×A :=
  (if b then if i=0 then δ*a else a else if i=0 then a else δ*a,
    if b then if i=0 then -1-δ*c else -c else if i=0 then -c else 1-δ*c)

def nativeEulerNormalizedPencilRow (b : Bool) (i : Fin 2) (t s a c δ : A) : A :=
  if b then if i=0 then δ*(a*s-c*t)-t else a*s-c*t
  else if i=0 then a*s-c*t else t+δ*(a*s-c*t)

private theorem rowCoeffs_map {D : Type u} [CommRing D] (φ : A →+* D)
    (b : Bool) (i : Fin 2) (a c δ : A) :
    (φ (rowCoeffs b i a c δ).1,φ (rowCoeffs b i a c δ).2) =
      rowCoeffs b i (φ a) (φ c) (φ δ) := by
  cases b <;> fin_cases i <;> simp [rowCoeffs]

theorem actual_native_Euler_row_lifts_pencil_conormal (I : Ideal A) (b : Bool) (i : Fin 2)
    (t s a c δ α β : A) (ht : t∈I) (hs : s∈I)
    (ha : Ideal.Quotient.mk I α =
      (rowCoeffs b i (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I c) (Ideal.Quotient.mk I δ)).1)
    (hb : Ideal.Quotient.mk I β =
      (rowCoeffs b i (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I c) (Ideal.Quotient.mk I δ)).2) :
    α*s+β*t-nativeEulerNormalizedPencilRow b i t s a c δ∈I^2 := by
  let C := rowCoeffs b i a c δ
  let q := Ideal.Quotient.mk I
  have hC := rowCoeffs_map q b i a c δ
  have hα : q α=q C.1 := ha.trans (congrArg Prod.fst hC).symm
  have hβ : q β=q C.2 := hb.trans (congrArg Prod.snd hC).symm
  have h := actual_native_linear_row_conormal_same_lifts I s t C.1 C.2 α β hs ht hα hβ
  have he : C.1*s+C.2*t=nativeEulerNormalizedPencilRow b i t s a c δ := by
    cases b <;> fin_cases i <;> simp [C,rowCoeffs,nativeEulerNormalizedPencilRow] <;> ring
  exact (congrArg (fun z => α*s+β*t-z∈I^2) he).mp h

end EPIPaperI.CobleSecondBlowupChart
