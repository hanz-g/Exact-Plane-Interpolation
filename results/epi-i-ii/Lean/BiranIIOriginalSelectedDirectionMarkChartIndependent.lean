import BiranIIOriginalMovingDirectionDistinctNearRoster
import BiranIIOriginalFiniteTwoStageEulerGeometry
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-! The original global first blowup mark of a fixed selected slope
is independent of the valid separator and chart representatives.
Compare on the ACTUAL intersection of the two native localization
opens, then use dense off-centre uniqueness in the separated original
blowup. No projective coordinate reassignment is needed. -/
namespace BiranII.OriginalSelectedDirectionMarkChartIndependent
open AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Incidence.Coble.PlaneBlowup
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open BiranII.NativeOriginalFirstDirectionMark
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionPrincipalRoster
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.NativeStandardProjectivePlaneIntegral
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

/- Two actual lifts into this integral original blowup agree if one is
an open immersion and their maps to the base agree. On the dense
complement of the exceptional divisor the official blowup restriction
is an isomorphism; separatedness extends the equality. -/
omit [Fintype ι] in
private theorem actual_original_blowup_open_lifts_unique
    (p : ι → k × k) (_hp : Function.Injective p) {Z : Scheme.{u}} [Nonempty Z]
    (f g : Z ⟶ (originalFiniteProjectiveCenter p).blowup) [IsOpenImmersion f]
    (h : f ≫ (originalFiniteProjectiveCenter p).blowupToBase =
      g ≫ (originalFiniteProjectiveCenter p).blowupToBase) : f = g := by
  let I := originalFiniteProjectiveCenter p
  let β := I.blowupToBase
  let π := originalGlobalFirstGround p
  let πP := Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)
  let _ : IsIntegral (originalPlane k) := actual_native_coordinate_projective_space_integral (0 : Fin 3)
  -- The actual nonempty common chart already witnesses nonemptiness of the
  -- blowup, even over a finite field. Its exceptional complement is dense.
  -- This proves that the centre is not all of the original plane without
  -- using any characteristic-zero rational-point avoidance.
  let _ : Nonempty I.blowup := ⟨f (Classical.choice (inferInstance : Nonempty Z))⟩
  let V : I.blowup.Opens := (I.comap β).support.compl
  have hV : (V : Set I.blowup).Nonempty :=
    I.isEffectiveCartier_comap_blowupToBase.dense_support_compl.nonempty
  have hSupp : I.support ≠ ⊤ := by
    obtain ⟨z,hz⟩ := hV
    have hz' : z ∈ (I.comap β).support.compl := hz
    rw [I.compl_support_comap β] at hz'
    have hNot : β z ∉ I.support := hz'
    intro hAll
    apply hNot
    exact (congrArg (fun A : TopologicalSpace.Closeds (originalPlane k) => β z ∈ A) hAll).mpr
      (show β z ∈ (⊤ : TopologicalSpace.Closeds (originalPlane k)) from Set.mem_univ _)
  let _ : IsIntegral I.blowup := Scheme.IdealSheafData.isIntegral_blowup (I := I) hSupp
  let _ : IsIntegral Z := isIntegral_of_isOpenImmersion f
  let _ : IsProper πP := original_projective_plane_to_coefficient_isProper k
  let _ : IsLocallyNoetherian (originalPlane k) := LocallyOfFiniteType.isLocallyNoetherian πP
  let _ : IsProper β := I.isProper_blowupToBase_of_isLocallyNoetherian
  let _ : IsProper π := inferInstanceAs (IsProper (β ≫ πP))
  let _ : IsSeparated π := inferInstance
  let _ : IsDominant f := inferInstance
  let U : Z.Opens := f ⁻¹ᵁ V
  have hU : Dense (U : Set Z) := f.dense_preimage_of_isDominant hV
  obtain ⟨x,hx⟩ := hU.nonempty
  let _ : Nonempty U.toScheme := ⟨⟨x,hx⟩⟩
  let _ : IsDominant U.ι := inferInstance
  let W : (originalPlane k).Opens := I.support.compl
  have hRange : Set.range (U.ι ≫ f ≫ β) ⊆ Set.range W.ι := by
    rintro _ ⟨y,rfl⟩
    rw [Scheme.Opens.range_ι]
    change β (f (U.ι y)) ∈ W
    have hy : f (U.ι y) ∈ (I.comap β).support.compl := y.property
    rw [I.compl_support_comap β] at hy
    exact hy
  let c : U.toScheme ⟶ W.toScheme := IsOpenImmersion.lift W.ι (U.ι ≫ f ≫ β) hRange
  have hc : c ≫ W.ι = U.ι ≫ f ≫ β := IsOpenImmersion.lift_fac _ _ _
  have hf : (U.ι ≫ f) ≫ β = c ≫ W.ι := (Category.assoc _ _ _).trans hc.symm
  have hg : (U.ι ≫ g) ≫ β = c ≫ W.ι :=
    (Category.assoc _ _ _).trans ((congrArg (fun r => U.ι ≫ r) h.symm).trans hc.symm)
  have hOpenEq : U.ι ≫ f = U.ι ≫ g :=
    (I.eq_comp_inv_blowupToBase_restrict_compl_support (U.ι ≫ f) c hf).trans
      (I.eq_comp_inv_blowupToBase_restrict_compl_support (U.ι ≫ g) c hg).symm
  have hGround : f ≫ π = g ≫ π := by
    change f ≫ β ≫ πP = g ≫ β ≫ πP
    exact (Category.assoc f β πP).symm.trans
      ((congrArg (fun b => b ≫ πP) h).trans (Category.assoc g β πP))
  exact ext_of_isDominant_of_isSeparated π hGround U.ι hOpenEq

theorem actual_original_global_selected_direction_mark_chart_independent
    (p : ι → k × k) (hp : Function.Injective p) (j : ι) (i : Fin 2)
    (s s' : R k)
    (a a' : actualReesIndex (center p))
    (e : Cut (center p) a s ≃+* NativeSelectedCutRing (p j) i s)
    (e' : Cut (center p) a' s' ≃+* NativeSelectedCutRing (p j) i s')
    (hCoe : ∀ f, e (coefficient (center p) a s f) = nativeSelectedCutBaseCoeff (p j) i s f)
    (hCoe' : ∀ f, e' (coefficient (center p) a' s' f) = nativeSelectedCutBaseCoeff (p j) i s' f)
    (hs : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (hs' : MvPolynomial.eval (markCoordinate (p j)) s' ≠ 0) (t : k) :
    originalGlobalSelectedDirectionMark p j i s a e hs t =
      originalGlobalSelectedDirectionMark p j i s' a' e' hs' t := by
  classical
  let A := NativeChart (p j) i
  let S := NativeSelectedCutRing (p j) i s
  let S' := NativeSelectedCutRing (p j) i s'
  let X := Spec (CommRingCat.of A)
  let β := (originalFiniteProjectiveCenter p).blowupToBase
  let r : A →+* S := localizedDirectionCoefficient (p j) i (nativeCoeff (p j) i s)
  let r' : A →+* S' := localizedDirectionCoefficient (p j) i (nativeCoeff (p j) i s')
  let jS : Spec (CommRingCat.of S) ⟶ X := Spec.map (CommRingCat.ofHom r)
  let jS' : Spec (CommRingCat.of S') ⟶ X := Spec.map (CommRingCat.ofHom r')
  let D := Spec (CommRingCat.of k)
  let m₀ : D ⟶ X := Spec.map (CommRingCat.ofHom (directionEval (p j) i t))
  let q : D ⟶ Spec (CommRingCat.of S) :=
    Spec.map (CommRingCat.ofHom (originalGlobalSelectedDirectionEval p j i s hs t))
  let q' : D ⟶ Spec (CommRingCat.of S') :=
    Spec.map (CommRingCat.ofHom (originalGlobalSelectedDirectionEval p j i s' hs' t))
  let v := originalGlobalSelectedDirectionPivot p j i s a e
  let v' := originalGlobalSelectedDirectionPivot p j i s' a' e'
  let _ : IsOpenImmersion jS :=
    Scheme.isOpenImmersion_SpecMap_localizationAway
      (R := CommRingCat.of (NativeChart (p j) i)) (nativeCoeff (p j) i s)
  let _ : IsOpenImmersion jS' :=
    Scheme.isOpenImmersion_SpecMap_localizationAway
      (R := CommRingCat.of (NativeChart (p j) i)) (nativeCoeff (p j) i s')
  let _ : IsOpenImmersion v := actual_original_global_selected_direction_pivot_open p j i s a e
  let _ : IsOpenImmersion v' := actual_original_global_selected_direction_pivot_open p j i s' a' e'
  have hρ : (originalGlobalSelectedDirectionEval p j i s hs t).comp r = directionEval (p j) i t := by
    apply RingHom.ext
    intro x
    exact actual_localized_direction_eval_on_coefficient (p j) i (nativeCoeff (p j) i s) t
      (actual_direction_base_separator_nonzero (p j) i s hs t) x
  have hρ' : (originalGlobalSelectedDirectionEval p j i s' hs' t).comp r' = directionEval (p j) i t := by
    apply RingHom.ext
    intro x
    exact actual_localized_direction_eval_on_coefficient (p j) i (nativeCoeff (p j) i s') t
      (actual_direction_base_separator_nonzero (p j) i s' hs' t) x
  have hq : q ≫ jS = m₀ := by
    change Spec.map (CommRingCat.ofHom (originalGlobalSelectedDirectionEval p j i s hs t)) ≫
      Spec.map (CommRingCat.ofHom r) = _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,hρ]
  have hq' : q' ≫ jS' = m₀ := by
    change Spec.map (CommRingCat.ofHom (originalGlobalSelectedDirectionEval p j i s' hs' t)) ≫
      Spec.map (CommRingCat.ofHom r') = _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,hρ']
  let U : X.Opens := jS.opensRange ⊓ jS'.opensRange
  have hUS : Set.range U.ι ⊆ Set.range jS := by
    rintro _ ⟨y,rfl⟩
    have hy : U.ι y ∈ jS.opensRange ∧ U.ι y ∈ jS'.opensRange := y.property
    exact Scheme.Hom.mem_opensRange.mp hy.1
  have hUS' : Set.range U.ι ⊆ Set.range jS' := by
    rintro _ ⟨y,rfl⟩
    have hy : U.ι y ∈ jS.opensRange ∧ U.ι y ∈ jS'.opensRange := y.property
    exact Scheme.Hom.mem_opensRange.mp hy.2
  have hM : Set.range m₀ ⊆ Set.range U.ι := by
    rintro _ ⟨y,rfl⟩
    rw [Scheme.Opens.range_ι]
    change m₀ y ∈ jS.opensRange ∧ m₀ y ∈ jS'.opensRange
    refine ⟨Scheme.Hom.mem_opensRange.mpr ⟨q y,?_⟩,
      Scheme.Hom.mem_opensRange.mpr ⟨q' y,?_⟩⟩
    · exact (Scheme.Hom.comp_apply q jS y).symm.trans (congrArg (fun f => f y) hq)
    · exact (Scheme.Hom.comp_apply q' jS' y).symm.trans (congrArg (fun f => f y) hq')
  let l₀ : D ⟶ U.toScheme := IsOpenImmersion.lift U.ι m₀ hM
  let l : U.toScheme ⟶ Spec (CommRingCat.of S) := IsOpenImmersion.lift jS U.ι hUS
  let l' : U.toScheme ⟶ Spec (CommRingCat.of S') := IsOpenImmersion.lift jS' U.ι hUS'
  have h₀ : l₀ ≫ U.ι = m₀ := IsOpenImmersion.lift_fac _ _ _
  have hl : l ≫ jS = U.ι := IsOpenImmersion.lift_fac _ _ _
  have hl' : l' ≫ jS' = U.ι := IsOpenImmersion.lift_fac _ _ _
  let _ : Nonempty U.toScheme := ⟨l₀ (⊥ : PrimeSpectrum k)⟩
  let _ : IsOpenImmersion (l ≫ jS) := Eq.mp
    (congrArg (fun g : U.toScheme ⟶ X => IsOpenImmersion g) hl.symm)
    (inferInstance : IsOpenImmersion U.ι)
  let _ : IsOpenImmersion l := IsOpenImmersion.of_comp l jS
  let f := l ≫ v
  let g := l' ≫ v'
  let _ : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion (l ≫ v))
  let c : X ⟶ originalPlane k :=
    Spec.map (CommRingCat.ofHom (nativeCoeff (p j) i)) ≫ parameterization k
  have hv : v ≫ β = jS ≫ c := by
    calc
      _ = Spec.map (CommRingCat.ofHom (r.comp (nativeCoeff (p j) i))) ≫ parameterization k :=
        actual_original_global_selected_direction_pivot_over_plane p j i s a e hCoe
      _ = _ := by
        change _ = Spec.map (CommRingCat.ofHom r) ≫
          Spec.map (CommRingCat.ofHom (nativeCoeff (p j) i)) ≫ parameterization k
        rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have hv' : v' ≫ β = jS' ≫ c := by
    calc
      _ = Spec.map (CommRingCat.ofHom (r'.comp (nativeCoeff (p j) i))) ≫ parameterization k :=
        actual_original_global_selected_direction_pivot_over_plane p j i s' a' e' hCoe'
      _ = _ := by
        change _ = Spec.map (CommRingCat.ofHom r') ≫
          Spec.map (CommRingCat.ofHom (nativeCoeff (p j) i)) ≫ parameterization k
        rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have hf : f ≫ β = U.ι ≫ c := by
    change (l ≫ v) ≫ β = _
    rw [Category.assoc,hv,← Category.assoc,hl]
  have hg : g ≫ β = U.ι ≫ c := by
    change (l' ≫ v') ≫ β = _
    rw [Category.assoc,hv',← Category.assoc,hl']
  have hfg : f = g := actual_original_blowup_open_lifts_unique p hp f g (hf.trans hg.symm)
  have hL : l₀ ≫ l = q := by
    apply (cancel_mono jS).mp
    rw [Category.assoc,hl,h₀,hq]
  have hL' : l₀ ≫ l' = q' := by
    apply (cancel_mono jS').mp
    rw [Category.assoc,hl',h₀,hq']
  change q ≫ v = q' ≫ v'
  calc
    _ = (l₀ ≫ l) ≫ v := congrArg (fun b => b ≫ v) hL.symm
    _ = l₀ ≫ f := Category.assoc _ _ _
    _ = l₀ ≫ g := congrArg (fun b => l₀ ≫ b) hfg
    _ = (l₀ ≫ l') ≫ v' := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun b => b ≫ v') hL'

/-- The identical near ray gives the identical actual marked morphism
on the original global first blowup, independently of valid separator
and chart representatives. -/
theorem actual_original_selected_near_ray_mark_chart_independent
    (p : ι → k × k) (hp : Function.Injective p) (j : ι)
    (s s' : R k)
    (a a' : Fin 2 → actualReesIndex (center p))
    (e : ∀ i, Cut (center p) (a i) s ≃+* NativeSelectedCutRing (p j) i s)
    (e' : ∀ i, Cut (center p) (a' i) s' ≃+* NativeSelectedCutRing (p j) i s')
    (hCoe : ∀ i f, e i (coefficient (center p) (a i) s f) = nativeSelectedCutBaseCoeff (p j) i s f)
    (hCoe' : ∀ i f, e' i (coefficient (center p) (a' i) s' f) = nativeSelectedCutBaseCoeff (p j) i s' f)
    (hs : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (hs' : MvPolynomial.eval (markCoordinate (p j)) s' ≠ 0) (d : k × k) :
    originalSelectedNearRayMark p j s a e hs d =
      originalSelectedNearRayMark p j s' a' e' hs' d :=
  actual_original_global_selected_direction_mark_chart_independent p hp j (originalNearPivot d)
    s s' (a (originalNearPivot d)) (a' (originalNearPivot d))
    (e (originalNearPivot d)) (e' (originalNearPivot d))
    (hCoe (originalNearPivot d)) (hCoe' (originalNearPivot d)) hs hs' (originalNearSlope d)

end
end BiranII.OriginalSelectedDirectionMarkChartIndependent
