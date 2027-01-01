import EPIPaperISexticOriginalCobleDVRSecondSelectedSections
import EPIPaperISexticOriginalCobleDVRSecondAffinePairLift
import EPIPaperISexticOriginalCobleOldSelectedMarkedLocalCartier

/-! The recovered actual selected pair. The old Cartier theorem is applied
to the exact preimage of the chosen U with the same original i, b, t₀, s₀.
Keep nonvanishing of the same old equation from the strict cut readback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open EPIOneMarkedRees
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] recoveredCobleDVRFirstLeft_openImmersion

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
local notation "R" => PowerSeries K
local notation "J" => center (originalCobleDVRMarkedArc K v)
local notation "J₀" => OriginalCobleOldCoordinateCenter K
local notation "G" => reesAlgebra.grade J
local notation "Y" => originalCobleDVRFirstGlued K v
local notation "Old" => OriginalCobleGluedOldArm K
local notation "j" => originalCobleDVRFirstLeft K v
local notation "g" => originalCobleDVROldToFirst K v
private abbrev selectedPairReduction : Plane K →+* Poly₂ K :=
  MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff : PowerSeries K →+* K)
local notation "d" t:arg s:arg => originalCobleDVRSelectedReesDenominator K v t s
local notation "τ" U:arg => originalCobleDVRSecondAffineTau K v U
local notation "V" U:arg => originalCobleDVRSecondAffineOldOpen K v U

private theorem oldGammaGenerator_of_open_eq (U₁ U₂ : (Old).affineOpens)
    (h : U₁ = U₂)
    (h₀ : ∃ a : Γ(Old,U₂.val), IsRegular a ∧ a ≠ 0 ∧
      (originalCobleStrictTransformIdeal K).ideal U₂ = Ideal.span (Set.singleton a)) :
    ∃ a : Γ(Old,U₁.val), IsRegular a ∧ a ≠ 0 ∧
      (originalCobleStrictTransformIdeal K).ideal U₁ = Ideal.span (Set.singleton a) := by
  subst U₁
  exact h₀

theorem originalCobleDVRSecondSelectedActual_pair_nonzero
    (i : Fin 10) (b : Fin 2) (t₀ : actualReesIndex J₀) (s₀ : Poly₂ K)
    (hs : s₀ ≠ 0) (ht : t₀.val = s₀ * markedGenerator (originalCobleAffineOrderedMark K i) b)
    (hI : (J₀).map (algebraMap (Poly₂ K) (Localization.Away s₀)) =
      (markedIdeal (originalCobleAffineOrderedMark K i)).map (algebraMap (Poly₂ K) (Localization.Away s₀)))
    (hKeep : IsCoprime (markedIdeal (originalCobleAffineOrderedMark K i))
      (Ideal.span (Set.singleton s₀))) :
    ∃ (t : actualReesIndex J) (s : Plane K) (U : (Y).affineOpens),
      (selectedPairReduction K) t.val = t₀.val ∧ (selectedPairReduction K) s = s₀ ∧
      U.val = j ''ᵁ Proj.basicOpen G (d t s) ∧
      g ⁻¹ᵁ U.val = (originalCobleOldSeparatorAffineOpen K t₀ s₀).val ∧
      ∃ a₀ : Γ(Old,(V U).val), IsRegular a₀ ∧ a₀ ≠ 0 ∧
        (originalCobleStrictTransformIdeal K).ideal (V U) = Ideal.span (Set.singleton a₀) ∧
        ∃ a : Γ(Y,U.val), originalCobleDVRSecondAffineReduction K v U a = a₀ ∧
          (originalCobleDVRSecondCenter K v).ideal U = Ideal.span ({τ U,a} : Set Γ(Y,U.val)) ∧
          ∀ x : Γ(Y,U.val), a*x ∈ Ideal.span (Set.singleton (τ U)) →
            x ∈ Ideal.span (Set.singleton (τ U)) := by
  obtain ⟨t,hT⟩ := originalCobleDVRSelectedIndex_lift K v t₀
  have hSurj : Function.Surjective (selectedPairReduction K) :=
    MvPolynomial.map_surjective (σ := Fin 2) (PowerSeries.constantCoeff : R →+* K)
      PowerSeries.constantCoeff_surj
  obtain ⟨s,hS⟩ := hSurj s₀
  let U := originalCobleDVRSelectedGluedAffineOpen K v t s
  let W := originalCobleOldSeparatorAffineOpen K t₀ s₀
  have hOld : g ⁻¹ᵁ U.val = W.val :=
    originalCobleDVRSelectedGluedAffineOpen_old_preimage K v t s t₀ s₀ hT hS
  have hV : V U = W := Subtype.ext hOld
  have hData : ∃ a₀ : Γ(Old,W.val), IsRegular a₀ ∧ a₀ ≠ 0 ∧
      (originalCobleStrictTransformIdeal K).ideal W = Ideal.span (Set.singleton a₀) := by
    obtain ⟨gCut,_hPrime,hN,_hF,_u₀,a₀,_F₀,_hu₀,hReg,_hE,hΓ,_hTotal,
      _hEq,_hUeq,hAeq,_hFeq⟩ := originalCobleOldSelectedMarked_local_Cartier K i b t₀ s₀ hs ht hI hKeep
    have hNe : a₀ ≠ 0 := by
      intro hz
      let e := originalCobleOldSeparatorSectionsEquiv K t₀ s₀
      have he : e a₀ = gCut := hAeq
      have hzCut : gCut = 0 := he.symm.trans
        ((congrArg (fun x : Γ(Old,W.val) => e x) hz).trans (map_zero e))
      apply hN
      rw [hzCut]
      exact zero_mem _
    exact ⟨a₀,hReg,hNe,hΓ⟩
  obtain ⟨a₀,hReg,hNe,hΓ⟩ := oldGammaGenerator_of_open_eq K (V U) W hV hData
  obtain ⟨a,ha,hI',hCancel⟩ :=
    originalCobleDVRSecondAffinePair_of_actual_old_cartier K v U a₀ hΓ hReg.left
  exact ⟨t,s,U,hT,hS,rfl,hOld,a₀,hReg,hNe,hΓ,a,ha,hI',hCancel⟩

/-- The previous public signature is retained as the direct projection of
the same selected witness. -/
theorem originalCobleDVRSecondSelectedActual_pair
    (i : Fin 10) (b : Fin 2) (t₀ : actualReesIndex J₀) (s₀ : Poly₂ K)
    (hs : s₀ ≠ 0) (ht : t₀.val = s₀ * markedGenerator (originalCobleAffineOrderedMark K i) b)
    (hI : (J₀).map (algebraMap (Poly₂ K) (Localization.Away s₀)) =
      (markedIdeal (originalCobleAffineOrderedMark K i)).map (algebraMap (Poly₂ K) (Localization.Away s₀)))
    (hKeep : IsCoprime (markedIdeal (originalCobleAffineOrderedMark K i))
      (Ideal.span (Set.singleton s₀))) :
    ∃ (t : actualReesIndex J) (s : Plane K) (U : (Y).affineOpens),
      (selectedPairReduction K) t.val = t₀.val ∧ (selectedPairReduction K) s = s₀ ∧
      U.val = j ''ᵁ Proj.basicOpen G (d t s) ∧
      g ⁻¹ᵁ U.val = (originalCobleOldSeparatorAffineOpen K t₀ s₀).val ∧
      ∃ a₀ : Γ(Old,(V U).val), IsRegular a₀ ∧
        (originalCobleStrictTransformIdeal K).ideal (V U) = Ideal.span (Set.singleton a₀) ∧
        ∃ a : Γ(Y,U.val), originalCobleDVRSecondAffineReduction K v U a = a₀ ∧
          (originalCobleDVRSecondCenter K v).ideal U = Ideal.span ({τ U,a} : Set Γ(Y,U.val)) ∧
          ∀ x : Γ(Y,U.val), a*x ∈ Ideal.span (Set.singleton (τ U)) →
            x ∈ Ideal.span (Set.singleton (τ U)) := by
  obtain ⟨t,s,U,hT,hS,hU,hOld,a₀,hReg,_hNe,hΓ,a,ha,hJ,hCancel⟩ :=
    originalCobleDVRSecondSelectedActual_pair_nonzero K v i b t₀ s₀ hs ht hI hKeep
  exact ⟨t,s,U,hT,hS,hU,hOld,a₀,hReg,hΓ,a,ha,hJ,hCancel⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
