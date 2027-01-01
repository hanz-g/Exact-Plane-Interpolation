import EPIPaperISexticOriginalCobleOldActualSeparatorFibreLeftOpen
import EPIPaperISexticOriginalCobleOldExceptionalFibreActualTwoCuts

/-! The two genuine polynomial arrows cover the full marked exceptional
left fibre, with their scheme maps to the same original left arm and
over the same labelled Spec K. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace BiranII EPIOneMarkedRees
open EPI.CobleReesSeparatorCut EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev OldMarkedFibre₁_projection := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
abbrev OldMarkedFibre₁_mark (i : Fin 10) :=
  affineSpecAt (originalCobleOldRosterA K i) (originalCobleOldRosterB K i)
abbrev OldMarkedFibre₁ (i : Fin 10) := pullback (OldMarkedFibre₁_projection K) (OldMarkedFibre₁_mark K i)
abbrev OldMarkedFibre₁_toLeft (i : Fin 10) := pullback.fst (OldMarkedFibre₁_projection K) (OldMarkedFibre₁_mark K i)
abbrev OldMarkedFibre₁_toK (i : Fin 10) := pullback.snd (OldMarkedFibre₁_projection K) (OldMarkedFibre₁_mark K i)
abbrev OldMarkedFibre₁_PolyChart := Spec (CommRingCat.of (Polynomial K))
abbrev OldMarkedFibre₁_PolyToK : OldMarkedFibre₁_PolyChart K ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))

private abbrev J := OriginalCobleOldCoordinateCenter K

structure ActualOldMarkedFibrePolynomialCover (i : Fin 10) where
  sep : Poly₂ K
  index : Fin 2 → actualReesIndex (J K)
  q : ∀ b : Fin 2, Cut (J K) (index b) sep →+* Polynomial K
  arrow : Fin 2 → (OldMarkedFibre₁_PolyChart K ⟶ OldMarkedFibre₁ K i)
  cartesian : ∀ b, IsPullback (arrow b) (Spec.map (CommRingCat.ofHom (q b))) (OldMarkedFibre₁_toLeft K i)
    (originalCobleOldActualSeparatorLeftArrow K (index b) sep)
  open_immersion : ∀ b, IsOpenImmersion (arrow b)
  projection : ∀ b, arrow b ≫ OldMarkedFibre₁_toK K i = OldMarkedFibre₁_PolyToK K
  ratio : ∀ b, q b (includeChart (J K) (index b) sep
    (reesChartRatio (J K) (index b) (index (originalOldOtherNativeIndex b)))) = Polynomial.X
  cover : Set.range (arrow 0) ∪ Set.range (arrow 1) = Set.univ

theorem actualCartesianOpensRange {S A B X : Scheme.{u}} {l : S ⟶ A} {q : S ⟶ B}
    {p : A ⟶ X} {f : B ⟶ X} [IsOpenImmersion l] [IsOpenImmersion f]
    (h : IsPullback l q p f) : l.opensRange = p ⁻¹ᵁ f.opensRange := by
  let e := h.isoPullback
  apply Opens.ext
  change Set.range l = ((p ⁻¹ᵁ f.opensRange) : Set A)
  have hL : Set.range l = Set.range (e.hom ≫ pullback.fst p f) :=
    congrArg (fun g : S ⟶ A => Set.range g) h.isoPullback_hom_fst.symm
  have hR : Set.range (e.hom ≫ pullback.fst p f) = Set.range (pullback.fst p f) :=
    congrArg (fun W : A.Opens => (W : Set A))
      (Scheme.Hom.opensRange_comp_of_isIso e.hom (pullback.fst p f))
  have hP : Set.range (pullback.fst p f) = ((p ⁻¹ᵁ f.opensRange) : Set A) :=
    congrArg (fun W : A.Opens => (W : Set A)) (Scheme.Hom.opensRange_pullbackFst f p)
  exact hL.trans (hR.trans hP)

theorem originalActualOldMarkedFibrePolynomialCover (i : Fin 10) :
    Nonempty (ActualOldMarkedFibrePolynomialCover K i) := by
  classical
  obtain ⟨s,t,hs,hKeep,_,hI,ht,hC⟩ :=
    originalCobleOldExceptionalLeftFibre_covered_by_its_two_separator_charts K i
  choose q l hCart hImm hK hRatio using
    (fun b => original_actual_old_marked_Ei_separator_affine_open K i b s t hs ht hI hKeep)
  refine ⟨⟨s,t,q,l,hCart,hImm,hK,hRatio,?_⟩⟩
  apply Set.eq_univ_iff_forall.mpr
  intro x
  let p := OldMarkedFibre₁_toLeft K i
  let j := originalCobleOldLeftEmbedding K
  let _ : IsOpenImmersion j := originalCobleOldLeftEmbedding_isOpenImmersion K
  have hx : x ∈ ⨆ b : Fin 2, (p ≫ j) ⁻¹ᵁ (originalCobleOldSeparatorAffineOpen K (t b) s).val :=
    (congrArg (fun U : (OldMarkedFibre₁ K i).Opens => x ∈ U) hC).mpr (by trivial)
  obtain ⟨b,hb⟩ := Opens.mem_iSup.mp hx
  let F := originalCobleOldActualSeparatorLeftArrow K (t b) s
  let _ : IsOpenImmersion F := originalCobleOldActualSeparatorLeftArrow_openImmersion K (t b) s
  let _ : IsOpenImmersion (l b) := hImm b
  have hR : (F ≫ j).opensRange = (originalCobleOldSeparatorAffineOpen K (t b) s).val :=
    originalCobleOldActualSeparatorLeftArrow_range_on_glued_old K (t b) s
  have hJ : (p ≫ j) ⁻¹ᵁ (F ≫ j).opensRange = p ⁻¹ᵁ F.opensRange := by
    rw [Scheme.Hom.comp_preimage, Scheme.Hom.opensRange_comp, Scheme.Hom.preimage_image_eq]
  rw [← hR, hJ, ← actualCartesianOpensRange (hCart b)] at hb
  have hRange : x ∈ Set.range (l b) := hb
  have hi : b = 0 ∨ b = 1 := by fin_cases b <;> decide
  rcases hi with h | h
  · exact Or.inl (h ▸ hRange)
  · exact Or.inr (h ▸ hRange)

end EPIPaperISexticProj.E0AlgebraicSpecialization
