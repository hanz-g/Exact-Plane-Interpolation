import BiranIIActualOriginalTheoremAFiniteGluing

/-! The actual original Theorem A on the original base field: same
ordered projections, actual official blowup, and the literal pullback
of the original D₀ (no residual identity pullback). This is the
one-system dense-open readback for Remark 3.4. -/
namespace BiranII.JointOrdinary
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

theorem actual_original_theorem_A_same_base_dense_open
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    (p : Spec (.of k) ⟶ Y) (hp : p ≫ π = 𝟙 (Spec (.of k)))
    (D₀ : InvertibleSheaf Y) (h₂ : Subsingleton (Cohomology D₀.obj 2))
    {ι : Type u} [Fintype ι] (q : ι → k × k) (hq : Function.Injective q)
    (n : ι → ℕ) (r : ℕ) (hn : ∃ i, 0 < n i)
    (hc : critical (jetLength n) r)
    (hInner :
      let Yᵢ := (originalFiniteProjectiveCenter q).blowup
      let _ : Yᵢ.Over (Spec (.of k)) := ⟨originalGlobalFirstGround q⟩
      Module.finrank k Γ(originalFiniteProjectiveWeightedLine q n ((r : ℤ)-1),⊤) = 0 ∧
      (tri r < jetLength n →
        Module.finrank k (Cohomology (originalFiniteProjectiveWeightedLine q n (r : ℤ)) 1) = 0)) :
    let C : Type u := ULift.{u} Unit
    let I : Y.IdealSheafData := ⨅ _ : C, p.ker
    let β := I.blowupToBase
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let _ : I.blowup.Over (Spec (.of k)) := ⟨β ≫ π⟩
    let χ : ℤ := (Module.finrank k (Cohomology D₀.obj 0) : ℤ) -
      (Module.finrank k (Cohomology D₀.obj 1) : ℤ)
    let out (j : ℕ) : ℤ := Module.finrank k Γ(siteTensor ((Scheme.Modules.pullback β).obj D₀.obj)
      ((p.ker^j).comap β).sheaf,⊤)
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
        let J : Y.IdealSheafData := ⨅ a : s, (m a).ker
        let K : Y.IdealSheafData := ∏ a : s, (m a).ker ^ n a.val.2
        let b := J.blowupToBase
        let _ : J.blowup.Over (Spec (.of k)) := ⟨b ≫ π⟩
        let L := siteTensor ((Scheme.Modules.pullback b).obj D₀.obj) (K.comap b).sheaf
        Module.Finite k Γ(L,⊤) ∧
          (Module.finrank k Γ(L,⊤) : ℤ) = max (χ - (jetLength n : ℤ)) 0 := by
  classical
  intro C I β ovY ovX χ out hOut hOut' s N
  let : Y.Over (Spec (.of k)) := ovY
  let : I.blowup.Over (Spec (.of k)) := ovX
  obtain ⟨_,_,_,G,hG,_,⟨t₀,_,ht₀⟩,hRead⟩ :=
    actual_original_theorem_A_finite_gluing π hProj p hp D₀ h₂ q hq n r hn hc hInner
      hOut hOut'
  let x₀ : ↥(Spec (.of (FractionRing (PowerSeries k)))) :=
    IsLocalRing.closedPoint (FractionRing (PowerSeries k))
  have hDistinct : orderedDistinctOpen π N ≠ ⊥ :=
    (Opens.ne_bot_iff_nonempty _).mpr ⟨t₀ x₀,(ht₀ x₀).2⟩
  refine ⟨G,hG,hDistinct,?_⟩
  intro t ht x hx hd m J K b ovZ L
  let : J.blowup.Over (Spec (.of k)) := ovZ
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
    let Jz : Y.IdealSheafData := ⨅ a : s, (z a).ker
    let Kz : Y.IdealSheafData := ∏ a : s, (z a).ker ^ n a.val.2
    let bz := Jz.blowupToBase
    let _ : Jz.blowup.Over (Spec (.of k)) := ⟨bz ≫ π⟩
    let Lz := siteTensor ((Scheme.Modules.pullback bz).obj
      ((Scheme.Modules.pullback (𝟙 Y)).obj D₀.obj)) (Kz.comap bz).sheaf
    Module.Finite k Γ(Lz,⊤) ∧
      (Module.finrank k Γ(Lz,⊤) : ℤ) = max (χ - (jetLength n : ℤ)) 0
  have hP' : P m' := hRead k (𝟙 Y) H t ht' x hx hd
  have hP : P m := Eq.mp (congrArg P hm) hP'
  let L' : J.blowup.Modules := siteTensor ((Scheme.Modules.pullback b).obj
    ((Scheme.Modules.pullback (𝟙 Y)).obj D₀.obj)) (K.comap b).sheaf
  have hL' : Module.Finite k Γ(L',⊤) ∧
      (Module.finrank k Γ(L',⊤) : ℤ) = max (χ - (jetLength n : ℤ)) 0 := hP
  let eD : (Scheme.Modules.pullback (𝟙 Y)).obj D₀.obj ≅ D₀.obj :=
    (Scheme.Modules.pullbackId Y).app D₀.obj
  let eL : L' ≅ L := TauCeti.SheafOfModules.tensorProductCongrLeft
    J.blowup.sheaf (N := (K.comap b).sheaf) ((Scheme.Modules.pullback b).mapIso eD)
  let eΓ₀ := ((Scheme.Modules.sectionsFunctor (⊤ : J.blowup.Opens)).mapIso eL).toLinearEquiv
  let eΓ : Γ(L',⊤) ≃ₗ[k] Γ(L,⊤) :=
    { toEquiv := eΓ₀.toEquiv
      map_add' := eΓ₀.map_add
      map_smul' := fun c v => by
        change eΓ₀ (baseRingToGlobalSections k J.blowup c • v) =
          baseRingToGlobalSections k J.blowup c • eΓ₀ v
        exact eΓ₀.map_smul _ _ }
  let : Module.Finite k Γ(L',⊤) := hL'.1
  exact ⟨Module.Finite.of_surjective eΓ.toLinearMap eΓ.surjective,
    (congrArg (fun z : ℕ => (z : ℤ)) eΓ.finrank_eq.symm).trans hL'.2⟩

end
end BiranII.JointOrdinary
