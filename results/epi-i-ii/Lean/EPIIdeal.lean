import BiranIIActualOriginalTheoremASameBaseDenseOpen

namespace EPI.I_II.Explicit
open EPIShared.ActualAtSitesMatrix
open BiranII BiranII.JointOrdinary
open TopologicalSpace
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open BiranII.JointGluing BiranII.OriginalInnerCriticalRanks
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeOrderedCartesianMarkedSections
open BiranII.NativeOfficialOrdinaryMarkedWeightedSections
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection EPI.ActualNativeFrameTransport
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

/-- II.A. Ordinary ordered points on a smooth projective surface. Read h⁰ on Y with the product of the marked point ideals, and use
jet ranks for the two inner cohomology groups. The two conditional tests drop out together when the length is triangular. -/
theorem partII_gluing
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩
      ∃ (N : ℕ) (i : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (N+1))) k)),
        IsClosedImmersion i ∧ i.IsOver (Spec (.of k)))
    (p : Spec (.of k) ⟶ Y) (hp : p ≫ π = 𝟙 (Spec (.of k)))
    (D₀ : Y.Modules)
    (line : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
      Nonempty (_root_.SheafOfModules.unit (Y.ringCatSheaf.over U) ≅ D₀.over U))
    (h₂ : Subsingleton (Cohomology D₀ 2))
    {ι : Type u} [Fintype ι] (q : ι → k × k) (hq : Function.Injective q)
    (n : ι → ℕ) (r : ℕ) (hn : ∃ i, 0 < n i)
    (hc : critical (jetLength n) r)
    (hInner : planeDim n q r = 0 ∧
      (tri r < jetLength n → planeDim n q (r+1) = tri (r+1) - jetLength n)) :
    let C : Type u := ULift.{u} Unit
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let χ : ℤ := (Module.finrank k (Cohomology D₀ 0) : ℤ) -
      (Module.finrank k (Cohomology D₀ 1) : ℤ)
    let out (j : ℕ) : ℤ := Module.finrank k Γ(siteTensor D₀ (p.ker^j).sheaf,⊤)
    out r = max (χ-tri r) 0 →
    (tri r < jetLength n → out (r+1) = max (χ-tri (r+1)) 0) →
    let s : Finset (Σ _ : C, ι) := Finset.univ
    let N := Fintype.card s
    ∃ G : (orderedPower π N).Opens,
      Dense (G : Set (orderedPower π N)) ∧ orderedDistinctOpen π N ≠ ⊥ ∧
      ∀ (t : Spec (.of k) ⟶ orderedPower π N)
        (_ht : t ≫ orderedGround π N = 𝟙 _)
        (x : Spec (.of k)), t x ∈ G → t x ∈ orderedDistinctOpen π N →
        let m (a : s) := t ≫ orderedProjection π N (Fintype.equivFin s a)
        let K : Y.IdealSheafData := ∏ a : s, (m a).ker ^ n a.val.2
        let L := siteTensor D₀ K.sheaf
        Module.Finite k Γ(L,⊤) ∧
          (Module.finrank k Γ(L,⊤) : ℤ) = max (χ - (jetLength n : ℤ)) 0 := by
  classical
  have proj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k := by
    intro ov
    let _ : Y.Over (Spec (.of k)) := ov
    obtain ⟨_,i,hi,hio⟩ := hProj
    exact Scheme.IsProjectiveOver.of_isClosedImmersion k i
  choose U hu e using line
  let atlas := TauCeti.AlgebraicGeometry.SheafOfModules.LocalTrivializations.ofForallMem Y
    (M := D₀) U hu (fun y => (e y).some)
  let D : InvertibleSheaf Y := ⟨D₀,atlas.isInvertible⟩
  intro C ovY χ out hOut hOut' s N
  let _ : Y.Over (Spec (.of k)) := ovY
  let m₀ : C → (Spec (.of k) ⟶ Y) := fun _ => p
  have hDistinct : Function.Injective (fun i : C => m₀ i (⊥ : PrimeSpectrum k)) :=
    fun i j _ => Subsingleton.elim i j
  have hFinite : Module.Finite k Γ(D₀,⊤) :=
    (actual_original_ordinary_surface_marked_hTwo_euler π proj m₀
      (fun _ => hp) hDistinct D h₂).1
  have hLow : planeExact n q r := hInner.1.trans (Nat.sub_eq_zero_of_le hc.1).symm
  have hAll : ∀ d : ℕ, planeExact n q d :=
    (all_cutoffs_iff (n := n) (p := q) hc).mpr ⟨hLow,hInner.2⟩
  have _pos := critical_positive hn hc
  obtain ⟨_,_,_,G,hG,_,⟨t₀,_,ht₀⟩,hRead⟩ :=
    actual_original_single_center_dense_base_exact π p hp D h₂ hFinite
      q hq n r hc hInner.1 ((bubble_coker_iff n q r hc).mpr (hAll (r+1))) hOut hOut'
  let x₀ : ↥(Spec (.of (FractionRing (PowerSeries k)))) :=
    IsLocalRing.closedPoint (FractionRing (PowerSeries k))
  have hDistinct : orderedDistinctOpen π N ≠ ⊥ :=
    (Opens.ne_bot_iff_nonempty _).mpr ⟨t₀ x₀,(ht₀ x₀).2⟩
  refine ⟨G,hG,hDistinct,?_⟩
  intro t ht x hx hd m K L
  have hRing : CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    exact Algebra.algebraMap_self_apply y
  have hSpec : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := by
    rw [hRing,Spec.map_id]
  let H : IsPullback (𝟙 Y) (Y ↘ Spec (.of k)) (Y ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    rw [hSpec]
    exact IsPullback.id_horiz _
  have ht' : t ≫ orderedGround (Y ↘ Spec (.of k)) N =
      Spec.map (CommRingCat.ofHom (algebraMap k k)) := ht.trans hSpec.symm
  let m' (a : s) : Spec (.of k) ⟶ Y :=
    configurationMark (k := k) (F := k) (I := s) (𝟙 Y) H t ht' a
  have hm : m' = m := by
    funext a
    have hh : m' a ≫ 𝟙 Y = m a := H.lift_fst _ _ _
    exact (Category.comp_id (m' a)).symm.trans hh
  let P (z : s → (Spec (.of k) ⟶ Y)) : Prop :=
    let Kz : Y.IdealSheafData := ∏ a : s, (z a).ker ^ n a.val.2
    let Lz := siteTensor ((Scheme.Modules.pullback (𝟙 Y)).obj D₀) Kz.sheaf
    Module.Finite k Γ(Lz,⊤) ∧
      (Module.finrank k Γ(Lz,⊤) : ℤ) = max (χ - (jetLength n : ℤ)) 0
  have hP' : P m' := hRead k (𝟙 Y) H t ht' x hx hd
  have hP : P m := Eq.mp (congrArg P hm) hP'
  let L' : Y.Modules := siteTensor ((Scheme.Modules.pullback (𝟙 Y)).obj D₀) K.sheaf
  have hL' : Module.Finite k Γ(L',⊤) ∧
      (Module.finrank k Γ(L',⊤) : ℤ) = max (χ - (jetLength n : ℤ)) 0 := hP
  let eD : (Scheme.Modules.pullback (𝟙 Y)).obj D₀ ≅ D₀ :=
    (Scheme.Modules.pullbackId Y).app D₀
  let eL : L' ≅ L := TauCeti.SheafOfModules.tensorProductCongrLeft Y.sheaf (N := K.sheaf) eD
  let eΓ₀ := ((Scheme.Modules.sectionsFunctor (⊤ : Y.Opens)).mapIso eL).toLinearEquiv
  let eΓ : Γ(L',⊤) ≃ₗ[k] Γ(L,⊤) :=
    { toEquiv := eΓ₀.toEquiv
      map_add' := eΓ₀.map_add
      map_smul' := fun c v => by
        change eΓ₀ (baseRingToGlobalSections k Y c • v) =
          baseRingToGlobalSections k Y c • eΓ₀ v
        exact eΓ₀.map_smul _ _ }
  let : Module.Finite k Γ(L',⊤) := hL'.1
  exact ⟨Module.Finite.of_surjective eΓ.toLinearMap eΓ.surjective,
    (congrArg (fun z : ℕ => (z : ℤ)) eΓ.finrank_eq.symm).trans hL'.2⟩

end
end EPI.I_II.Explicit
