import EPIPaperISexticOriginalCobleOldSeparatorResidualTransport
import EPIPaperISexticOriginalCobleReesSexticCoordinateReadback
import EPICobleActualNativeReesExceptionalPrimeOnCut

/-! Read the genuine divided equation in the original old chart. The
inputs are the exact two original coefficient maps on the separator
comparison, the literal selected index, and the native one-mark factor
and nonmembership obtained before cutting. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero
open EPIOneMarkedRees EPIOneMarkedRees.Overlap EPIOneMarkedRees.IdealSections.Principal
open EPIOneMarkedRees.NativePolynomial
open scoped AlgebraicGeometry

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleOldSelectedCut_residual_of_native_factor
    (i : Fin 10) (j : Fin 2) (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) (s : Poly₂ K)
    (e : OriginalCobleOldSelectedCutRing K t s ≃+* OriginalCobleOneMarkCutRing K i j s)
    (G : NativeChart (originalCobleAffineOrderedMark K i) j)
    (ht : t.val = s * markedGenerator (originalCobleAffineOrderedMark K i) j)
    (hCoeff : ∀ x : Poly₂ K, e (originalCobleOldSelectedCutMap K t s
        (algebraMap (Poly₂ K) (OriginalCobleOldReesChartRing K t) x)) =
      originalCobleOneMarkCutCoeff K i j s x)
    (hF : nativeCoeff (originalCobleAffineOrderedMark K i) j (literalOriginalY0Equation K) =
        (nativeCoeff (originalCobleAffineOrderedMark K i) j
          (markedGenerator (originalCobleAffineOrderedMark K i) j))^2 * G)
    (hs : nativeCoeff (originalCobleAffineOrderedMark K i) j s ∉
      Ideal.span (Set.singleton (nativeCoeff (originalCobleAffineOrderedMark K i) j
        (markedGenerator (originalCobleAffineOrderedMark K i) j))))
    (hG : G ∉ Ideal.span (Set.singleton (nativeCoeff (originalCobleAffineOrderedMark K i) j
        (markedGenerator (originalCobleAffineOrderedMark K i) j)))) :
    let u := originalCobleOldSelectedCutException K t s
    let F := originalCobleOldSelectedCutSextic K t s
    (Ideal.span {u}).IsPrime ∧
      ∃ g : OriginalCobleOldSelectedCutRing K t s, g ∉ Ideal.span {u} ∧ F = u^2*g := by
  let p := originalCobleAffineOrderedMark K i
  let ψ := nativeCoeff p j
  let r := ψ (markedGenerator p j)
  let L := OriginalCobleOneMarkCutRing K i j s
  let q : NativeChart p j →+* L :=
    algebraMap (NativeChart p j) (Localization.Away (nativeCoeff p j s))
  let u := originalCobleOldSelectedCutException K t s
  let F := originalCobleOldSelectedCutSextic K t s
  let α := originalCobleOldSelectedCutMap K t s
  let φ := algebraMap (Poly₂ K) (OriginalCobleOldReesChartRing K t)
  let C : Poly₂ K →+* L := q.comp ψ
  have hu : e u = C s * q r := by
    calc
      e u = C t.val := hCoeff t.val
      _ = C (s * markedGenerator p j) := congrArg C ht
      _ = _ := map_mul C _ _
  have hf : e F = (q r)^2 * q G := by
    have h0 : originalCobleOldReesSexticPullback K t = φ (literalOriginalY0Equation K) :=
      originalCobleOldReesSexticPullback_eq_polynomial K t
    calc
      e F = e (α (φ (literalOriginalY0Equation K))) := congrArg (fun z => e (α z)) h0
      _ = C (literalOriginalY0Equation K) := hCoeff (literalOriginalY0Equation K)
      _ = q (r^2*G) := congrArg q hF
      _ = (q r)^2 * q G := (map_mul q _ _).trans
        (congrArg (fun z : L => z * q G) (map_pow q r 2))
  obtain ⟨hP, hN⟩ := nativePolynomial_radiusIdeal_prime_and_nonmem_after_cut p j s G hs hG
  exact originalCobleOldSelectedCut_residual_transfer K i j t s e (q G) hu hf hP hN

end EPIPaperISexticProj.E0AlgebraicSpecialization
