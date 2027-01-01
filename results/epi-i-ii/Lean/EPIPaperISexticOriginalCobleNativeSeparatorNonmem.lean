import EPIPaperISexticOriginalCobleAffineCenterMarkedCut

/-! A chosen separator does not enter the native exceptional ideal at
its own mark. Use the already checked native contraction in power one;
no additional residue probe, new mark, or polynomial chart is needed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open BiranII EPIPaperI.ActualPlaneChartZero
open EPIOneMarkedRees EPIOneMarkedRees.Overlap

universe u
variable {K : Type u} [Field K]

private theorem not_mem_of_marked_coprime (p : K × K) (s : R K)
    (h : IsCoprime (markedIdeal p) (Ideal.span {s})) : s ∉ markedIdeal p := by
  intro hs
  let P := markedIdeal p
  have hle : Ideal.span ({s} : Set (R K)) ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr hs
  obtain ⟨a,ha,b,hb,hab⟩ := Ideal.isCoprime_iff_exists.mp h
  have habP : a+b ∈ P := add_mem ha (hle hb)
  have hOne : (1 : R K) ∈ P :=
    (congrArg (fun x : R K => x ∈ P) hab).mp habP
  have hEval : MvPolynomial.eval (markCoordinate p) (1 : R K) = 0 :=
    EPI.MarkedCenter.eval_zero p hOne
  exact one_ne_zero ((map_one (MvPolynomial.eval (markCoordinate p))).symm.trans hEval)

private theorem native_exception_span (p : K × K) (j : Fin 2) :
    (markedIdeal p).map (nativeCoeff p j) =
      Ideal.span ({nativeCoeff p j (markedGenerator p j)} : Set (NativeChart p j)) := by
  let t : actualReesIndex (markedIdeal p) :=
    ⟨markedGenerator p j, markedGenerator_mem p j,
      (EPIOneMarkedRees.Overlap.Fractions.markedGenerator_prime p j).ne_zero⟩
  exact actualReesChart_ideal_principal (markedIdeal p) t

theorem originalCobleNativeSeparator_not_mem_exception (p : K × K) (j : Fin 2) (s : R K)
    (hKeep : IsCoprime (markedIdeal p) (Ideal.span {s})) :
    nativeCoeff p j s ∉ Ideal.span ({nativeCoeff p j (markedGenerator p j)} : Set (NativeChart p j)) := by
  intro hs
  have hmap : nativeCoeff p j s ∈ (markedIdeal p).map (nativeCoeff p j) :=
    (congrArg (fun Q : Ideal (NativeChart p j) => nativeCoeff p j s ∈ Q)
      (native_exception_span p j)).mpr hs
  have h : nativeCoeff p j s ∈ (markedIdeal p ^ 1).map (nativeCoeff p j) := by
    simpa only [pow_one] using hmap
  have hmem : s ∈ markedIdeal p := by
    simpa only [pow_one] using (nativeChart_contraction p j 1 s).mp h
  exact not_mem_of_marked_coprime p s hKeep hmem

end EPIPaperISexticProj.E0AlgebraicSpecialization
