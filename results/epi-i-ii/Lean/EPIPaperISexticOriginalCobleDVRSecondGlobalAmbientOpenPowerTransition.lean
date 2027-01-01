import EPIPaperISexticOriginalCobleDVRSecondGlobalAmbientNativePowerOverlap

/-! Before closed pullback, identify the transition of the original
exceptional power as an equality of sections on the actual range of
the same ambient native overlap arrow. The map to the native overlap
ring is the canonical global-section isomorphism for that arrow. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u

namespace EPI.ActualOpenRangeCoefficient

private theorem top_le_preimage_range {A X : Scheme.{u}} (j : A ⟶ X)
    [IsOpenImmersion j] :
    (⊤ : A.Opens) ≤ j ⁻¹ᵁ j.opensRange := by
  intro x _
  change j x ∈ Set.range j
  exact Set.mem_range_self x

theorem actual_open_range_global_sections_inv {A X : Scheme.{u}} (j : A ⟶ X)
    [IsOpenImmersion j] :
    (IsOpenImmersion.ΓIsoTop j).inv =
      j.appLE j.opensRange ⊤ (top_le_preimage_range j) := by
  simp only [IsOpenImmersion.ΓIsoTop, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv,
    eqToIso.inv, eqToHom_op, Iso.symm_inv, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]

def actual_open_range_coordinate_iso {R : CommRingCat.{u}} {X : Scheme.{u}}
    (j : Spec R ⟶ X) [IsOpenImmersion j] : Γ(X,j.opensRange) ≅ R :=
  (IsOpenImmersion.ΓIsoTop j).symm ≪≫ Scheme.ΓSpecIso R

theorem actual_open_range_coordinate_restrict {R : CommRingCat.{u}} {X : Scheme.{u}}
    (j : Spec R ⟶ X) [IsOpenImmersion j] (V : X.Opens) (h : j.opensRange ≤ V)
    (hTop : ⊤ ≤ j ⁻¹ᵁ V) (a : Γ(X,V)) :
    (actual_open_range_coordinate_iso j).hom (X.presheaf.map (homOfLE h).op a) =
      (Scheme.ΓSpecIso R).hom (j.appLE V ⊤ hTop a) := by
  have hComp : X.presheaf.map (homOfLE h).op ≫ (IsOpenImmersion.ΓIsoTop j).inv =
      j.appLE V ⊤ hTop := by
    rw [actual_open_range_global_sections_inv, Scheme.Hom.map_appLE]
  exact congrArg (Scheme.ΓSpecIso R).hom (ConcreteCategory.congr_hom hComp a)

end EPI.ActualOpenRangeCoefficient

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.ActualOpenRangeCoefficient
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev V (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
private abbrev b (U : (F K v).affineOpens) := originalCobleDVRSecondGlobalReesChart K v U
private abbrev j (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlap K v U t s
private abbrev g (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (q : ℕ) :=
  originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator K v U t q

theorem originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    IsOpenImmersion (j K v U t s) := by
  let d := ambientNativeOverlapArrow (I K v U) t s
  let hD : IsOpenImmersion d := inferInstanceAs (IsOpenImmersion
    (ambientNativeOverlapArrow (I K v U) t s))
  let hB : IsOpenImmersion (b K v U) := originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v U
  exact @IsOpenImmersion.comp _ _ _ d (b K v U) hD hB

attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

abbrev originalCobleDVRSecondGlobalAmbientNativeOverlapOpen
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) : (X K v).Opens :=
  (j K v U t s).opensRange

def originalCobleDVRSecondGlobalAmbientNativeOverlapCoordinates
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    Γ(X K v,(j K v U t s).opensRange) ≅ CommRingCat.of (reesOverlap (I K v U) t s) := by
  exact actual_open_range_coordinate_iso (j K v U t s)

private theorem top_le_preimage_of_opensRange_le {A Y : Scheme.{u}} {f : A ⟶ Y}
    [IsOpenImmersion f] {U : Y.Opens} (h : f.opensRange ≤ U) : (⊤ : A.Opens) ≤ f ⁻¹ᵁ U := by
  intro x _
  change f x ∈ U
  exact h (show f x ∈ Set.range f from Set.mem_range_self x)

theorem originalCobleDVRSecondGlobalAmbientNativeOverlap_generator_transition
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) (q : ℕ)
    (ht : (j K v U t s).opensRange ≤ V K v U t)
    (hs : (j K v U t s).opensRange ≤ V K v U s) :
    let C := originalCobleDVRSecondGlobalAmbientNativeOverlapCoordinates K v U t s
    let r := C.inv (reesOverlapLeftRing (I K v U) t s (reesChartRatio (I K v U) t s))
    (X K v).toLocallyRingedSpace.toSheafedSpace.toPresheafedSpace.presheaf.map (homOfLE hs).op (g K v U s q) =
      r^q * (X K v).toLocallyRingedSpace.toSheafedSpace.toPresheafedSpace.presheaf.map (homOfLE ht).op (g K v U t q) := by
  let C := originalCobleDVRSecondGlobalAmbientNativeOverlapCoordinates K v U t s
  let r := C.inv (reesOverlapLeftRing (I K v U) t s (reesChartRatio (I K v U) t s))
  let g₀ := (X K v).toLocallyRingedSpace.toSheafedSpace.toPresheafedSpace.presheaf.map (homOfLE ht).op (g K v U t q)
  let g₁ := (X K v).toLocallyRingedSpace.toSheafedSpace.toPresheafedSpace.presheaf.map (homOfLE hs).op (g K v U s q)
  let _ := originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion K v U t s
  let H₀ := top_le_preimage_of_opensRange_le ht
  let H₁ := top_le_preimage_of_opensRange_le hs
  let c := reesOverlapLeftRing (I K v U) t s (reesChartRatio (I K v U) t s)
  have e₀ : C.hom g₀ = (Scheme.ΓSpecIso _).hom
      ((j K v U t s).appLE (V K v U t) ⊤ H₀ (g K v U t q)) :=
    actual_open_range_coordinate_restrict (j K v U t s) (V K v U t) ht H₀ (g K v U t q)
  have e₁ : C.hom g₁ = (Scheme.ΓSpecIso _).hom
      ((j K v U t s).appLE (V K v U s) ⊤ H₁ (g K v U s q)) :=
    actual_open_range_coordinate_restrict (j K v U t s) (V K v U s) hs H₁ (g K v U s q)
  have h := originalCobleDVRSecondGlobalAmbientNativeOverlap_generators_read K v U t s q H₀ H₁
  have hS : C.hom g₁ = C.hom g₀ * c^q :=
    e₁.trans (h.trans (congrArg (fun a : reesOverlap (I K v U) t s => a * c^q) e₀.symm))
  change g₁ = r^q * g₀
  apply (ConcreteCategory.bijective_of_isIso C.hom).1
  have hr : C.hom r = c := C.inv_hom_id_apply c
  have hm : C.hom (r^q * g₀) = c^q * C.hom g₀ := by
    rw [map_mul,map_pow,hr]
  exact hS.trans ((mul_comm (C.hom g₀) (c^q)).trans hm.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
