import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaCartesian

/-! Section readback of the true moving conductor affine along the
original embedded Γ_A. The ring map is exactly the native closed
quotient used for the residual/coframe, not a separately transported map. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open EPIOneMarkedRees HomogeneousLocalization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev J₀ := OriginalCobleOldCoordinateCenter K
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev d (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedReesDenominator K v t (1 : Plane K)
private abbrev hd (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedReesDenominator_degree K v t (1 : Plane K)
private abbrev B (t : actualReesIndex (J K v)) :=
  CommRingCat.of (Away (reesAlgebra.grade (J K v)) (d K v t))
private abbrev j (t : actualReesIndex (J K v)) := recoveredCobleDVRNativeSelectedChart K v (d K v t) (hd K v t)
private abbrev U (t : actualReesIndex (J K v)) := originalCobleDVRSelectedGluedAffineOpen K v t 1
private abbrev E (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedSectionsEquiv K v t 1 (U K v t) rfl
private abbrev A := CommRingCat.of (SrcA K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev w := originalCobleGammaConormalAChart K ≫ originalCobleDVRSecondCenterInclusion K v

variable (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v))
variable (ht : (ρ K) t.val = s.val)
variable (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
variable (hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
  Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val)))

theorem originalCobleDVRCanonicalNativeGamma_sections_read
    (x : Γ(Y K v,(U K v t).val)) :
    ∃ h : (⊤ : (Spec (A K)).Opens) ≤ w K v ⁻¹ᵁ (U K v t).val,
      (Scheme.ΓSpecIso (A K)).hom ((w K v).appLE (U K v t).val ⊤ h x) =
        originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp (E K v t x) := by
  let f := j K v t
  let V := (U K v t).val
  let ψ : B K v t ⟶ A K := CommRingCat.ofHom (originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp)
  let q := Spec.map ψ
  let z := w K v
  have hq : q ≫ f = z := (originalCobleDVRCanonicalNativeGamma_cartesian K v s t ht hn hp).w
  have hf : (⊤ : (Spec (B K v t)).Opens) ≤ f ⁻¹ᵁ V :=
    recoveredCobleDVRNativeSelectedChart_top_le K v (d K v t) (hd K v t) (U K v t) rfl
  have hTop : (⊤ : (Spec (A K)).Opens) ≤ q ⁻¹ᵁ (⊤ : (Spec (B K v t)).Opens) :=
    q.preimage_top.symm.le
  have h : (⊤ : (Spec (A K)).Opens) ≤ z ⁻¹ᵁ V := by
    rw [← hq,Scheme.Hom.comp_preimage]
    exact hTop.trans (q.preimage_mono hf)
  refine ⟨h,?_⟩
  let a := f.appLE V ⊤ hf
  let b := q.appLE ⊤ ⊤ hTop
  have hb : b = q.appTop := q.appLE_eq_app
  have hComp : a ≫ b = z.appLE V ⊤ h :=
    (Scheme.Hom.appLE_comp_appLE q f V ⊤ ⊤ hf hTop).trans
      (Scheme.Hom.congr_appLE _ hq _ _ _ h)
  have hx : E K v t x = ((a ≫ (Scheme.ΓSpecIso (B K v t)).hom).hom x) :=
    recoveredCobleDVRNativeSelectedSections_apply K v (d K v t) (hd K v t) (U K v t) rfl x
  have hm : b ≫ (Scheme.ΓSpecIso (A K)).hom =
      (Scheme.ΓSpecIso (B K v t)).hom ≫ ψ :=
    (congrArg (fun y => y ≫ (Scheme.ΓSpecIso (A K)).hom) hb).trans
      (Scheme.ΓSpecIso_naturality ψ)
  have H : z.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (A K)).hom =
      (a ≫ (Scheme.ΓSpecIso (B K v t)).hom) ≫ ψ := by
    calc
      _ = (a ≫ b) ≫ (Scheme.ΓSpecIso (A K)).hom := congrArg (fun y => y ≫ _) hComp.symm
      _ = a ≫ (b ≫ (Scheme.ΓSpecIso (A K)).hom) := Category.assoc _ _ _
      _ = a ≫ ((Scheme.ΓSpecIso (B K v t)).hom ≫ ψ) := congrArg (fun y => a ≫ y) hm
      _ = _ := (Category.assoc _ _ _).symm
  exact (ConcreteCategory.congr_hom H x).trans (congrArg ψ hx.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
