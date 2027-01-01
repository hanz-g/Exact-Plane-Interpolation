import EPIPaperISexticOriginalCobleOldSeparatorPrincipalResidual
import EPIPaperISexticOriginalCobleAffineCenterMarkedCut
import EPICobleActualNativeReesPolynomialRead

/-! Transport the divided equation back through the actual selected
comparison. The factor of the separator unit is squared, and the
nonvanishing residual is carried back via the same exceptional ideal. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero
open EPIOneMarkedRees EPIOneMarkedRees.Overlap EPIOneMarkedRees.IdealSections.Principal
open scoped AlgebraicGeometry

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev awayCoefficient {A : Type u} [CommRing A] (d : A) : A →+* Localization.Away d :=
  algebraMap A (Localization.Away d)

private theorem awayCoefficient_unit {A : Type u} [CommRing A] (d : A) :
    IsUnit (awayCoefficient d d) :=
  IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d

abbrev OriginalCobleOneMarkCutRing (i : Fin 10) (j : Fin 2) (s : Poly₂ K) :=
  Localization.Away (nativeCoeff (originalCobleAffineOrderedMark K i) j s)

abbrev originalCobleOneMarkCutCoeff (i : Fin 10) (j : Fin 2) (s x : Poly₂ K) :
    OriginalCobleOneMarkCutRing K i j s :=
  awayCoefficient (A := NativeChart (originalCobleAffineOrderedMark K i) j)
    (nativeCoeff (originalCobleAffineOrderedMark K i) j s)
    (nativeCoeff (originalCobleAffineOrderedMark K i) j x)

abbrev originalCobleOneMarkCutRadius (i : Fin 10) (j : Fin 2) (s : Poly₂ K) :
    OriginalCobleOneMarkCutRing K i j s :=
  originalCobleOneMarkCutCoeff K i j s (markedGenerator (originalCobleAffineOrderedMark K i) j)

theorem originalCobleOldSelectedCut_residual_transfer
    (i : Fin 10) (j : Fin 2) (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) (s : Poly₂ K)
    (e : OriginalCobleOldSelectedCutRing K t s ≃+* OriginalCobleOneMarkCutRing K i j s)
    (G : OriginalCobleOneMarkCutRing K i j s)
    (he : e (originalCobleOldSelectedCutException K t s) =
      originalCobleOneMarkCutCoeff K i j s s * originalCobleOneMarkCutRadius K i j s)
    (hF : e (originalCobleOldSelectedCutSextic K t s) =
      (originalCobleOneMarkCutRadius K i j s)^2 * G)
    (hP : (Ideal.span {originalCobleOneMarkCutRadius K i j s}).IsPrime)
    (hG : G ∉ Ideal.span {originalCobleOneMarkCutRadius K i j s}) :
    let u := originalCobleOldSelectedCutException K t s
    let F := originalCobleOldSelectedCutSextic K t s
    (Ideal.span {u}).IsPrime ∧
      ∃ g : OriginalCobleOldSelectedCutRing K t s, g ∉ Ideal.span {u} ∧ F = u^2*g := by
  let S := OriginalCobleOldSelectedCutRing K t s
  let L := OriginalCobleOneMarkCutRing K i j s
  let u := originalCobleOldSelectedCutException K t s
  let F := originalCobleOldSelectedCutSextic K t s
  let v := originalCobleOneMarkCutRadius K i j s
  let σs := originalCobleOneMarkCutCoeff K i j s s
  have hUnit : IsUnit σs :=
    awayCoefficient_unit (A := NativeChart (originalCobleAffineOrderedMark K i) j)
      (nativeCoeff (originalCobleAffineOrderedMark K i) j s)
  let σ := hUnit.unit
  have hσ : (↑σ : L) = σs := hUnit.unit_spec
  let g : S := e.symm ((↑(σ⁻¹) : L)^2 * G)
  have he' : e u = (↑σ : L) * v :=
    he.trans (congrArg (fun z : L => z * v) hσ.symm)
  let P : Ideal S := Ideal.span {u}
  let Q : Ideal L := Ideal.span {v}
  have hMap : P.map e.toRingHom = Q := by
    change (Ideal.span {u}).map e.toRingHom = Ideal.span {v}
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {e u} = Ideal.span {v}
    rw [he']
    exact Ideal.span_singleton_mul_left_unit (show IsUnit (↑σ : L) from ⟨σ,rfl⟩) v
  have hPre : P = Q.comap e.toRingHom :=
    (Ideal.comap_map_of_bijective e.toRingHom e.bijective).symm.trans
      (congrArg (Ideal.comap e.toRingHom) hMap)
  let _ : Q.IsPrime := hP
  have hpc : (Q.comap e.toRingHom).IsPrime := Ideal.IsPrime.comap e.toRingHom
  have hp : P.IsPrime := hPre.symm ▸ hpc
  have hRead : (↑σ : L)^2 * e g = G := by
    change (↑σ : L)^2 * e (e.symm ((↑(σ⁻¹) : L)^2 * G)) = G
    rw [e.apply_symm_apply, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hg : g ∉ P := by
    intro h
    have hmem : g ∈ Q.comap e.toRingHom :=
      (congrArg (fun A : Ideal S => g ∈ A) hPre).mp h
    have h' : e g ∈ Q := hmem
    have h'' : (↑σ : L)^2 * e g ∈ Q := Ideal.mul_mem_left Q _ h'
    exact hG (hRead ▸ h'')
  have hf : F = u^2*g := by
    apply e.injective
    calc
      e F = v^2 * G := hF
      _ = v^2 * ((↑σ : L)^2 * e g) := congrArg (fun z : L => v^2*z) hRead.symm
      _ = (e u)^2 * e g := by rw [he', mul_pow]; ac_rfl
      _ = e (u^2*g) := ((map_mul e (u^2) g).trans
        (congrArg (fun z : L => z * e g) (map_pow e u 2))).symm
  exact ⟨hp, g, hg, hf⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
