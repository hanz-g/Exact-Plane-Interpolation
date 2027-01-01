import EPIOneMarkedReesOffCenterVPreimage
import EPIOneMarkedReesOffCenterUPreimage

/-! Read the true one-mark native Rees charts into their standard polynomial coordinates, using
the public affine-blowup universal property. This packet proves the forward map and three
readbacks, not its inverse. -/
noncomputable section
namespace EPIOneMarkedRees.NativePolynomial
open EPIOneMarkedRees.Overlap EPIOneMarkedRees.IdealSections.Principal

universe u
variable {K : Type u} [Field K]

private abbrev U : R K := MvPolynomial.X (0 : Fin 2)
private abbrev T : R K := MvPolynomial.X (1 : Fin 2)

private def planePolynomial (p : K × K) (i : Fin 2) : R K →ₐ[K] R K :=
  MvPolynomial.aeval (fun j : Fin 2 =>
    MvPolynomial.C (markCoordinate p j) + (if j=i then U else U*T))

private theorem planePolynomial_markedGenerator (p : K × K) (i j : Fin 2) :
    planePolynomial p i (markedGenerator p j) = if j=i then U else U*T := by
  let g : Fin 2 → R K := fun j =>
    MvPolynomial.C (markCoordinate p j) + (if j=i then U else U*T)
  have hX : planePolynomial p i (MvPolynomial.X j) = g j := MvPolynomial.aeval_X g j
  have hC : planePolynomial p i (MvPolynomial.C (markCoordinate p j)) =
      MvPolynomial.C (markCoordinate p j) := MvPolynomial.aeval_C g (markCoordinate p j)
  rw [markedGenerator, map_sub, hX, hC]
  change (_ + _) - _ = _
  exact add_sub_cancel_left _ _

private theorem markedPolynomial_ideal (p : K × K) (i : Fin 2) :
    (markedIdeal p).map (planePolynomial p i).toRingHom ≤ Ideal.span {(U : R K)} := by
  rw [markedIdeal, Ideal.map_span]
  apply Ideal.span_le.mpr
  rintro z ⟨_,⟨j,rfl⟩,rfl⟩
  change planePolynomial p i (markedGenerator p j) ∈ _
  rw [planePolynomial_markedGenerator]
  by_cases h : j=i
  · rw [ite_eq_left h]
    exact Ideal.subset_span (Set.mem_singleton _)
  · rw [ite_eq_right h]
    exact Ideal.mem_span_singleton.mpr ⟨T,rfl⟩

private def affineLiftFromMarked {B : Type u} [CommRing B] [Algebra (R K) B]
    (p : K × K) (i : Fin 2)
    (hI : (markedIdeal p).map (algebraMap (R K) B) ≤
      Ideal.span {algebraMap (R K) B (markedGenerator p i)})
    (hr : IsLeftRegular (algebraMap (R K) B (markedGenerator p i))) :
    AffineChart p i →ₐ[R K] B := by
  let S := Localization.Away (markedGenerator p i)
  let hS : IsLocalization.Away (markedGenerator p i) S := by
    change IsLocalization (Submonoid.powers (markedGenerator p i))
      (Localization (Submonoid.powers (markedGenerator p i)))
    infer_instance
  exact @Ideal.affineBlowupLift (R K) inferInstance (markedIdeal p) (markedGenerator p i)
    S inferInstance inferInstance hS B inferInstance inferInstance hI hr

private def affineToPolynomialData (p : K × K) (i : Fin 2) :
    {f : AffineChart p i →+* R K //
      ∀ a : R K, f (algebraMap (R K) (AffineChart p i) a) = planePolynomial p i a} := by
  let _ : Algebra (R K) (R K) := (planePolynomial p i).toRingHom.toAlgebra
  have he : algebraMap (R K) (R K) (markedGenerator p i) = (U : R K) := by
    change planePolynomial p i (markedGenerator p i) = _
    rw [planePolynomial_markedGenerator, ite_eq_left rfl]
  have hr : IsLeftRegular (algebraMap (R K) (R K) (markedGenerator p i)) := by
    rw [he]
    exact fun _ _ h => mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 2)) h
  have hI : (markedIdeal p).map (algebraMap (R K) (R K)) ≤
      Ideal.span {algebraMap (R K) (R K) (markedGenerator p i)} := by
    rw [he]
    exact markedPolynomial_ideal p i
  let f : AffineChart p i →ₐ[R K] R K := affineLiftFromMarked p i hI hr
  refine ⟨f.toRingHom, fun a => ?_⟩
  change f (algebraMap (R K) (AffineChart p i) a) = algebraMap (R K) (R K) a
  exact f.commutes a

private def affineToPolynomial (p : K × K) (i : Fin 2) : AffineChart p i →+* R K :=
  (affineToPolynomialData p i).val

private theorem affineToPolynomial_coeff (p : K × K) (i : Fin 2) (a : R K) :
    affineToPolynomial p i (algebraMap (R K) (AffineChart p i) a) =
      planePolynomial p i a :=
  (affineToPolynomialData p i).property a

/-- This arrow has the actual homogeneous degree-zero localization as its
domain; only the codomain is a polynomial presentation. -/
def chartToPolynomial (p : K × K) (i : Fin 2) : NativeChart p i →+* R K :=
  (affineToPolynomial p i).comp (chartEquiv p i).toRingHom

private theorem chartToPolynomial_coeff (p : K × K) (i : Fin 2) (a : R K) :
    chartToPolynomial p i (nativeCoeff p i a) = planePolynomial p i a := by
  let : Algebra (R K) (NativeChart p i) :=
    HomogeneousLocalization.algebra (actualGrading p) (Submonoid.powers (degreeOne p i))
  let e : NativeChart p i ≃ₐ[R K] AffineChart p i := chartEquiv p i
  have h : chartEquiv p i (nativeCoeff p i a) = algebraMap (R K) (AffineChart p i) a := by
    change e (algebraMap (R K) (NativeChart p i) a) = algebraMap (R K) (AffineChart p i) a
    exact AlgEquiv.commutes (R := R K) (A₁ := NativeChart p i) (A₂ := AffineChart p i) e a
  exact (congrArg (affineToPolynomial p i) h).trans (affineToPolynomial_coeff p i a)

theorem chartToPolynomial_marked (p : K × K) (i j : Fin 2) :
    chartToPolynomial p i (nativeCoeff p i (markedGenerator p j)) =
      if j=i then MvPolynomial.X (0 : Fin 2) else MvPolynomial.X (0 : Fin 2)*MvPolynomial.X (1 : Fin 2) :=
  (chartToPolynomial_coeff p i (markedGenerator p j)).trans (planePolynomial_markedGenerator p i j)

theorem chartToPolynomial_leftRatio (p : K × K) :
    chartToPolynomial p 0 (leftRatio p) = MvPolynomial.X (1 : Fin 2) := by
  have h : chartToPolynomial p 0 (nativeCoeff p 0 (markedGenerator p 1)) =
      chartToPolynomial p 0 (nativeCoeff p 0 (markedGenerator p 0) * leftRatio p) :=
    congrArg (chartToPolynomial p 0) (left_native_v_eq_u_mul_ratio p)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [map_mul, chartToPolynomial_marked, chartToPolynomial_marked, ite_eq_right h10,
    ite_eq_left rfl] at h
  exact mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 2)) h.symm

theorem chartToPolynomial_rightRatio (p : K × K) :
    chartToPolynomial p 1 (rightRatio p) = MvPolynomial.X (1 : Fin 2) := by
  have h : chartToPolynomial p 1 (nativeCoeff p 1 (markedGenerator p 0)) =
      chartToPolynomial p 1 (nativeCoeff p 1 (markedGenerator p 1) * rightRatio p) :=
    congrArg (chartToPolynomial p 1) (right_native_u_eq_v_mul_ratio p)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [map_mul, chartToPolynomial_marked, chartToPolynomial_marked, ite_eq_right h01,
    ite_eq_left rfl] at h
  exact mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 2)) h.symm

/-- Read a constant through the same native forward map. -/
theorem chartToPolynomial_constant (p : K × K) (i : Fin 2) (c : K) :
    chartToPolynomial p i (nativeCoeff p i (MvPolynomial.C c)) = MvPolynomial.C c :=
  (chartToPolynomial_coeff p i (MvPolynomial.C c)).trans (MvPolynomial.aeval_C _ c)

/-- Read one of the original affine variables, before any exceptional quotient. -/
theorem chartToPolynomial_variable (p : K × K) (i j : Fin 2) :
    chartToPolynomial p i (nativeCoeff p i (MvPolynomial.X j)) =
      MvPolynomial.C (markCoordinate p j) + (if j=i then (MvPolynomial.X (0 : Fin 2) : R K) else
        MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) :=
  (chartToPolynomial_coeff p i (MvPolynomial.X j)).trans (MvPolynomial.aeval_X _ j)

end EPIOneMarkedRees.NativePolynomial
