import EPIPaperISexticOriginalCobleDVRCommonAffineSameOriginalSextic
import EPIPaperISexticOriginalCobleDVRCanonicalSelectedRadiusReadback
import EPIPaperISexticOriginalCobleDVRShiftedRadialSamePhysicalRadius
import EPIPaperISexticOriginalCobleDVRFirstResidualCorrectionModuloRadius

/-! Compare the genuine canonical H and the moving branch's specific
directional polynomial on the preimage of one common physical affine.
The only additional hypothesis is regularity of the old canonical radius,
not equality of arbitrary replacements for F, τ or the two radii. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center separator Plane)
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIOneMarkedRees HomogeneousLocalization
open scoped AlgebraicGeometry
universe u

private theorem map_residual_equal {R S : Type u} [CommRing R] [CommRing S] (r : R →+* S)
    (F u g τ H : R) (h : F-u^2*g=τ*H) :
    r F-(r u)^2*r g = r τ*r H := by
  simpa only [map_sub,map_mul,map_pow] using congrArg (fun z : R => r z) h

private theorem reverse_residual_sign {R : Type u} [CommRing R] (F u g τ H b : R)
    (h : u^2*g-(F-τ*H)=τ^2*b) : F-u^2*g-τ*H=τ^2*(-b) := by
  calc
    _ = -(u^2*g-(F-τ*H)) := by ring
    _ = -(τ^2*b) := congrArg (fun z : R => -z) h
    _ = _ := by ring

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev L := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev O (t : actualReesIndex (J K v)) := originalCobleDVRSelectedGluedAffineOpen K v t 1
private abbrev U (i : Fin 10) (c : K) := originalCobleDVRShiftedRadialOpen K v i c
private abbrev d (t : actualReesIndex (J K v)) := originalCobleDVRSelectedReesDenominator K v t 1
private abbrev B (t : actualReesIndex (J K v)) := Away (reesAlgebra.grade (J K v)) (d K v t)
private abbrev E (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedSectionsEquiv K v t 1 (O K v t) rfl
private abbrev β (t : actualReesIndex (J K v)) := originalCobleDVRReesAwayCoeff K v (d K v t)
private abbrev canonU (t : actualReesIndex (J K v)) := β K v t t.val
private abbrev canonF (t : actualReesIndex (J K v)) :=
  β K v t ((MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K))
    (literalOriginalY0Equation K))
private abbrev canonTau (t : actualReesIndex (J K v)) :=
  β K v t (MvPolynomial.C (PowerSeries.X : PowerSeries K))
private abbrev τ (V : (Y K v).affineOpens) := originalCobleDVRSecondAffineTau K v V
private abbrev r {U V : (Y K v).Opens} (h : U ≤ V) : Γ(Y K v,V) ⟶ Γ(Y K v,U) :=
  (Y K v).presheaf.map (homOfLE h).op
private abbrev q (V : (Y K v).affineOpens) := originalCobleDVRSecondAffineReduction K v V
private abbrev shiftG (i : Fin 10) (c : K) := originalCobleDVRShiftedRadialSectionEval K v i c
  (originalCobleEulerDVRDirectionalPolynomial K v i)

theorem originalCobleDVRCanonicalAndShifted_actual_old_remainder
    (t : actualReesIndex (J K v)) (i : Fin 10) (c : K)
    (V : (Y K v).affineOpens) (h₀ : V.val ≤ (O K v t).val) (h₁ : V.val ≤ (U K v i c).val)
    (g H : B K v t) (hF : canonF K v t-(canonU K v t)^2*g = canonTau K v t*H)
    (hR : IsRegular (q K v V (r K v h₀ (originalCobleDVRCanonicalSelectedRadius K v t)))) :
    ∃ C : Γ(OriginalCobleGluedOldArm K,(originalCobleDVRSecondAffineOldOpen K v V).val),
      q K v V (r K v h₀ ((E K v t).symm H)) - q K v V (r K v h₁ (shiftG K v i c)) =
        (q K v V (r K v h₀ (originalCobleDVRCanonicalSelectedRadius K v t)))^2*C := by
  let E₀ := E K v t
  let F₀ := originalCobleDVRCanonicalSelectedSextic K v t
  let u₀ := originalCobleDVRCanonicalSelectedRadius K v t
  let F₁ := originalCobleDVRShiftedRadialSectionEval K v i c (literalOriginalY0Equation K)
  let u₁ := originalCobleDVRShiftedRadialSectionU K v i c
  let H₁ := shiftG K v i c
  let r₀ := (r K v h₀).hom
  let r₁ := (r K v h₁).hom
  let Q := q K v V
  let a := τ K v V
  have hτ₀ : E₀.symm (canonTau K v t) = τ K v (O K v t) := by
    have h := originalCobleDVRSelectedSections_tau K v t 1 (O K v t) rfl
    exact (congrArg E₀.symm h.symm).trans (E₀.symm_apply_apply _)
  have hF₀ : F₀-u₀^2*(E₀.symm g) = (τ K v (O K v t))*(E₀.symm H) := by
    exact (map_residual_equal E₀.symm.toRingHom _ _ _ _ _ hF).trans
      (congrArg (fun z => z*(E₀.symm H)) hτ₀)
  obtain ⟨g₁,hg₁⟩ := originalCobleDVRShiftedRadialResidual_on_sections K v i c
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hg₁
  have hF₁ : (F₁-τ K v (U K v i c)*H₁)-u₁^2*g₁ = (τ K v (U K v i c))^2*(-b) := by
    have h' := reverse_residual_sign F₁ u₁ g₁ (τ K v (U K v i c)) H₁ b hb
    exact (sub_right_comm F₁ (τ K v (U K v i c)*H₁) (u₁^2*g₁)).trans h'
  have hFsame : r₀ F₀ = r₁ F₁ := originalCobleDVRCommonAffine_same_original_sextic K v t i c V h₀ h₁
  have ha₀ : r₀ (τ K v (O K v t)) = a := originalCobleDVRFirstAffineTau_restrict K v (O K v t) V h₀
  have ha₁ : r₁ (τ K v (U K v i c)) = a := originalCobleDVRFirstAffineTau_restrict K v (U K v i c) V h₁
  have h₀' : r₀ F₀-(r₀ u₀)^2*(r₀ (E₀.symm g)) = a * r₀ (E₀.symm H) :=
    (map_residual_equal r₀ _ _ _ _ _ hF₀).trans (congrArg (fun z => z*r₀ (E₀.symm H)) ha₀)
  have h₁' : r₀ F₀-(r₁ u₁)^2*(r₁ g₁)-a * r₁ H₁ ∈ Ideal.span (Set.singleton (a^2)) := by
    apply Ideal.mem_span_singleton.mpr
    refine ⟨r₁ (-b),?_⟩
    have hh : r₁ F₁-r₁ (τ K v (U K v i c))*r₁ H₁-(r₁ u₁)^2*r₁ g₁ =
        (r₁ (τ K v (U K v i c)))^2*r₁ (-b) := by
      simpa only [map_sub,map_mul,map_pow] using congrArg (fun x => r₁ x) hF₁
    have h' := hh.trans (congrArg (fun z => z^2*r₁ (-b)) ha₁)
    calc
      r₀ F₀-(r₁ u₁)^2*r₁ g₁-a*r₁ H₁ = r₁ F₁-a*r₁ H₁-(r₁ u₁)^2*r₁ g₁ :=
        (sub_right_comm _ _ _).trans (congrArg (fun z => z-a*r₁ H₁-(r₁ u₁)^2*r₁ g₁) hFsame)
      _ = r₁ F₁-r₁ (τ K v (U K v i c))*r₁ H₁-(r₁ u₁)^2*r₁ g₁ :=
        congrArg (fun z => r₁ F₁-z*r₁ H₁-(r₁ u₁)^2*r₁ g₁) ha₁.symm
      _ = a^2*r₁ (-b) := h'
  have hI₀ : (L K v).ideal V = Ideal.span (Set.singleton (r₀ u₀)) :=
    ((L K v).map_ideal h₀).symm.trans
      ((congrArg (Ideal.map r₀) (originalCobleDVRCanonicalSelectedRadius_generates K v t)).trans
        ((Ideal.map_span r₀ (Set.singleton u₀)).trans (congrArg Ideal.span Set.image_singleton)))
  have hI₁ : (L K v).ideal V = Ideal.span (Set.singleton (r₁ u₁)) :=
    ((L K v).map_ideal h₁).symm.trans
      ((congrArg (Ideal.map r₁) (originalCobleDVRShiftedResidual_radius_generates_actual_first_exceptional K v i c)).trans
        ((Ideal.map_span r₁ (Set.singleton u₁)).trans (congrArg Ideal.span Set.image_singleton)))
  exact originalCobleDVRFirst_residual_correction_mod_radius_squared K v V (r₀ F₀) (r₀ u₀) (r₁ u₁)
    (r₀ (E₀.symm g)) (r₁ g₁) (r₀ (E₀.symm H)) (r₁ H₁)
    (hI₀.symm.trans hI₁) hR h₀' h₁'

end EPIPaperISexticProj.E0AlgebraicSpecialization
