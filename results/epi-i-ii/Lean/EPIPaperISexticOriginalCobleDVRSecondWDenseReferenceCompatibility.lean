import EPIPaperISexticOriginalCobleDVRSecondWProjectiveDenseOverlap

/-! On the actual integral original W, compatibility with one nonempty
reference open implies pairwise compatibility on all actual open
refinements. Use the genuine triple pullback, whose first projection
is dominant because it is the preimage of the dense reference open
under an open immersion. The overlap itself may be empty. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v

theorem originalCobleDVRSecondW_reference_open_compatibility
    {X₀ X₁ X₂ : Scheme.{u}}
    (a₀ : X₀ ⟶ W K v) (a₁ : X₁ ⟶ W K v) (a₂ : X₂ ⟶ W K v)
    [IsOpenImmersion a₀] [IsOpenImmersion a₁] [IsOpenImmersion a₂] [Nonempty X₀]
    (f₀ : X₀ ⟶ standardBinaryProj K) (f₁ : X₁ ⟶ standardBinaryProj K)
    (f₂ : X₂ ⟶ standardBinaryProj K)
    (h₁ : pullback.fst a₀ a₁≫f₀=pullback.snd a₀ a₁≫f₁)
    (h₂ : pullback.fst a₀ a₂≫f₀=pullback.snd a₀ a₂≫f₂) :
    pullback.fst a₁ a₂≫f₁=pullback.snd a₁ a₂≫f₂ := by
  let T := pullback a₁ a₂
  let p₁ := pullback.fst a₁ a₂
  let p₂ := pullback.snd a₁ a₂
  let c := p₁≫a₁
  let V := pullback c a₀
  let i := pullback.fst c a₀
  let r := pullback.snd c a₀
  let _ : IsIntegral (W K v) := originalCobleDVRSecondGlobalW_isIntegral K v
  let _ : IsOpenImmersion p₁ := inferInstance
  let _ : IsOpenImmersion c := IsOpenImmersion.comp _ _
  let _ : IsReduced T := isReduced_of_isOpenImmersion c
  have hd : Dense (Set.range (a₀ : X₀ → W K v)) :=
    (IsOpenImmersion.isOpen_range a₀).dense (Set.range_nonempty a₀)
  have hi : Dense (Set.range (i : V → T)) := by
    rw [Scheme.Pullback.range_fst]
    exact hd.preimage c.isOpenMap
  let _ : IsDominant i := (isDominant_iff i).mpr hi
  have hc : i≫p₁≫a₁=r≫a₀ := pullback.condition
  have hd' : i≫p₂≫a₂=r≫a₀ :=
    (congrArg (fun z => i≫z) (pullback.condition (f := a₁) (g := a₂)).symm).trans hc
  let b₁ := pullback.lift r (i≫p₁) ((hc.symm).trans (Category.assoc _ _ _).symm)
  let b₂ := pullback.lift r (i≫p₂) ((hd'.symm).trans (Category.assoc _ _ _).symm)
  have e₁ : r≫f₀=i≫p₁≫f₁ := by
    have hfst : b₁≫pullback.fst a₀ a₁=r := pullback.lift_fst _ _ _
    have hsnd : b₁≫pullback.snd a₀ a₁=i≫p₁ := pullback.lift_snd _ _ _
    calc
      _ = (b₁≫pullback.fst a₀ a₁)≫f₀ := congrArg (·≫f₀) hfst.symm
      _ = b₁≫pullback.fst a₀ a₁≫f₀ := Category.assoc _ _ _
      _ = b₁≫pullback.snd a₀ a₁≫f₁ := congrArg (b₁≫·) h₁
      _ = (b₁≫pullback.snd a₀ a₁)≫f₁ := (Category.assoc _ _ _).symm
      _ = _ := (congrArg (·≫f₁) hsnd).trans (Category.assoc _ _ _)
  have e₂ : r≫f₀=i≫p₂≫f₂ := by
    have hfst : b₂≫pullback.fst a₀ a₂=r := pullback.lift_fst _ _ _
    have hsnd : b₂≫pullback.snd a₀ a₂=i≫p₂ := pullback.lift_snd _ _ _
    calc
      _ = (b₂≫pullback.fst a₀ a₂)≫f₀ := congrArg (·≫f₀) hfst.symm
      _ = b₂≫pullback.fst a₀ a₂≫f₀ := Category.assoc _ _ _
      _ = b₂≫pullback.snd a₀ a₂≫f₂ := congrArg (b₂≫·) h₂
      _ = (b₂≫pullback.snd a₀ a₂)≫f₂ := (Category.assoc _ _ _).symm
      _ = _ := (congrArg (·≫f₂) hsnd).trans (Category.assoc _ _ _)
  exact ext_of_isDominant i (e₁.symm.trans e₂)

end EPIPaperISexticProj.E0AlgebraicSpecialization
