import EPIPaperISexticOriginalCobleDVRShiftedRadialActualResidual
import EPIPaperISexticOriginalCobleDVREulerActualBranchDirectionalJet

/-! Transport the true moving residual out of the homogeneous localization
and into the actual structure sheaf of the same selected first-family open.
The uniformizer is the actual coefficient pullback there. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj BiranII EPIOneMarkedRees HomogeneousLocalization AlgebraicGeometry
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev U := originalCobleDVRShiftedRadialOpen K v
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev t := originalCobleDVRShiftedRadialIndex K v
private abbrev s (i : Fin 10) := separator (originalCobleDVRMarkedArc K v) i
private abbrev D (i : Fin 10) (c : K) :=
  originalCobleDVRSelectedReesDenominator K v (t K v i c) (s K v i)
private abbrev B (i : Fin 10) (c : K) :=
  HomogeneousLocalization.Away (reesAlgebra.grade (J K v)) (D K v i c)
private abbrev σ (i : Fin 10) (c : K) :=
  originalCobleDVRSelectedChartCoeff K v (t K v i c) (s K v i)
private abbrev β (i : Fin 10) (c : K) :=
  originalCobleDVRReesAwayCoeff K v (D K v i c)
private abbrev τ (i : Fin 10) (c : K) := originalCobleDVRSecondAffineTau K v (U K v i c)

private abbrev E (i : Fin 10) (c : K) : Γ(Y K v,(U K v i c).val) ≃+* B K v i c :=
  originalCobleDVRSelectedSectionsEquiv K v (t K v i c) (s K v i) (U K v i c) rfl

private def nativeEval (i : Fin 10) (c : K) : Poly₂ K →+* B K v i c :=
  MvPolynomial.eval₂Hom ((σ K v i c).comp (PowerSeries.C : K →+* PowerSeries K))
    (fun j : Fin 2 => β K v i c (MvPolynomial.X j))

def originalCobleDVRShiftedRadialSectionEval (i : Fin 10) (c : K) :
    Poly₂ K →+* Γ(Y K v,(U K v i c).val) :=
  (E K v i c).symm.toRingHom.comp (nativeEval K v i c)

abbrev originalCobleDVRShiftedRadialSectionU (i : Fin 10) (c : K) :
    Γ(Y K v,(U K v i c).val) :=
  (E K v i c).symm (originalCobleDVRShiftedSelectedNativeU K v i c)

theorem originalCobleDVRShiftedRadialSectionU_native_readback (i : Fin 10) (c : K) :
    E K v i c (originalCobleDVRShiftedRadialSectionU K v i c) =
      originalCobleDVRShiftedSelectedNativeU K v i c :=
  (E K v i c).apply_symm_apply _

private theorem moveRadialResidual {A₀ B₀ : Type u} [CommRing A₀] [CommRing B₀]
    (r : B₀ →+* A₀) (u g F e G b : B₀) (τ₀ : A₀)
    (hτ : r e = τ₀) (h : u^2*g-(F-e*G)=e^2*b) :
    (r u)^2*r g-(r F-τ₀*r G)=τ₀^2*r b := by
  have hh := congrArg r h
  simpa only [map_sub,map_mul,map_pow,hτ] using hh

theorem originalCobleDVRShiftedRadialResidual_on_sections (i : Fin 10) (c : K) :
    let U := U K v i c
    let φ := originalCobleDVRShiftedRadialSectionEval K v i c
    let u := originalCobleDVRShiftedRadialSectionU K v i c
    let τ := originalCobleDVRSecondAffineTau K v U
    let F := literalOriginalY0Equation K
    ∃ g : Γ(Y K v,U.val),
      u^2*g - (φ F - τ * φ (originalCobleEulerDVRDirectionalPolynomial K v i)) ∈
        Ideal.span (Set.singleton (τ^2)) := by
  let T := E K v i c
  let u := originalCobleDVRShiftedSelectedNativeU K v i c
  let e := σ K v i c PowerSeries.X
  let F := literalOriginalY0Equation K
  let G := originalCobleEulerDVRDirectionalPolynomial K v i
  let f := nativeEval K v i c
  let I := Ideal.span (Set.singleton (e^2))
  let q := Ideal.Quotient.mk I
  let k : K →+* B K v i c := (σ K v i c).comp (PowerSeries.C : K →+* PowerSeries K)
  let x : Fin 2 → B K v i c := fun j => β K v i c (MvPolynomial.X j)
  let f' := MvPolynomial.eval₂Hom (q.comp k) (q ∘ x)
  have hf (P : Poly₂ K) : f' P = q (f P) :=
    (RingHom.congr_fun (MvPolynomial.comp_eval₂Hom k x q) P).symm
  have hC (a : K) : f (MvPolynomial.C a) = k a := MvPolynomial.eval₂Hom_C _ _ _
  obtain ⟨g,hg⟩ := originalCobleDVRShiftedSelected_residual_mod_tau_sq K v i c
  have hRight : q (f F-e*f G) = f' F - q e *
      (f' (MvPolynomial.pderiv 0 F) * q (k (v i).1) +
        f' (MvPolynomial.pderiv 1 F) * q (k (v i).2)) := by
    have hG : f G = f (MvPolynomial.pderiv 0 F) * k (v i).1 +
        f (MvPolynomial.pderiv 1 F) * k (v i).2 := by
      unfold G originalCobleEulerDVRDirectionalPolynomial F
      simp only [map_add,map_mul,hC]
    calc
      _ = q (f F) - q (e*f G) := map_sub q _ _
      _ = q (f F) - q e * q (f G) := congrArg (fun z => q (f F)-z) (map_mul q _ _)
      _ = _ := by
        rw [hG, map_add q, map_mul q, map_mul q, hf, hf, hf]
  have hRaw : u^2*g - (f F-e*f G) ∈ I :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (hg.trans hRight.symm)
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hRaw
  have hτ : T.symm e = τ K v i c := by
    have h := originalCobleDVRSelectedSections_tau K v (t K v i c) (s K v i) (U K v i c) rfl
    exact (congrArg T.symm h.symm).trans (T.symm_apply_apply _)
  refine ⟨T.symm g,Ideal.mem_span_singleton.mpr ⟨T.symm b,?_⟩⟩
  exact moveRadialResidual T.symm.toRingHom u g (f F) e (f G) b (τ K v i c) hτ hb

end EPIPaperISexticProj.E0AlgebraicSpecialization
