import BiranIIActualOriginalFiniteMarkedTowerTotalTransforms
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.Blowup.Modification
import BiranIIJointOrdinaryReducedMarks

/-! II, Lemma 10.2. The actual composite blowdown, the actual images of
all successive marked points, and effective Cartier ideals for their
literal total transforms. Distinct infinitely near marks may have the
same image in the original plane. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

def originalMarkedTowerDown
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {n : ℕ}
    (T : OriginalMarkedPlaneTower k X π n) : X ⟶ originalPlane k := by
  induction T with
  | base => exact 𝟙 _
  | @step Y π n r T m hp distinct ih =>
    exact (⨅ i, (m i).ker : Y.IdealSheafData).blowupToBase ≫ ih

def originalMarkedTowerPlaneMarks
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {n : ℕ}
    (T : OriginalMarkedPlaneTower k X π n) :
    Fin n → (Spec (.of k) ⟶ originalPlane k) := by
  induction T with
  | base => exact Fin.elim0
  | @step Y π n r T m hp distinct ih =>
    exact Fin.addCases ih (fun j => m j ≫ originalMarkedTowerDown T)

private theorem totalIdealClass_eq_of_eq {X : Scheme.{u}} {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) (hIJ : I = J) :
    mk hI.toInvertibleSheaf = mk hJ.toInvertibleSheaf := by
  subst J
  rfl

theorem actual_original_marked_total_transform_ideal_roster
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {n : ℕ}
    {T : OriginalMarkedPlaneTower k X π n}
    {H : LineBundleClass X} {E : Fin n → LineBundleClass X}
    (hRoster : OriginalMarkedTotalTransformRoster k T H E) :
    originalMarkedTowerDown T ≫ Proj.toSpecCoeff (grade k) = π ∧
    IsDominant (originalMarkedTowerDown T) ∧ IsProper (originalMarkedTowerDown T) ∧
    (∀ i, originalMarkedTowerPlaneMarks T i ≫ Proj.toSpecCoeff (grade k) =
      𝟙 (Spec (.of k))) ∧
    H = LineBundleClass.pullback (originalMarkedTowerDown T) (originalPlaneHyperplaneClass k) ∧
    ∃ (J : Fin n → X.IdealSheafData) (hJ : ∀ i, (J i).IsEffectiveCartier),
      (∀ i, mk (hJ i).toInvertibleSheaf = (E i)⁻¹) ∧
      ∀ (i : Fin n) (x : X), x ∈ ((J i).support : Set X) →
        originalMarkedTowerDown T x =
          originalMarkedTowerPlaneMarks T i (⊥ : PrimeSpectrum k) := by
  classical
  induction hRoster with
  | base =>
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact Category.id_comp _
    · change IsDominant (𝟙 (originalPlane k))
      infer_instance
    · change IsProper (𝟙 (originalPlane k))
      infer_instance
    · intro i
      exact Fin.elim0 i
    · exact (LineBundleClass.pullback_id _).symm
    · exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,
        fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | @step Y π n r T m hp distinct H E _hPrior hCart ih =>
    obtain ⟨hg,hDom,hProperG,hMarks,hH,J,hJ,hClass,hSupport⟩ := ih
    obtain ⟨_H₀,_E₀,_hR,hBasis⟩ := actual_original_finite_marked_tower_total_transforms T
    unfold OriginalTotalTransformBasisInput at hBasis
    obtain ⟨hIntY,hProperY,hSmoothY,_hProjY,_hRest⟩ := hBasis
    let _ : IsIntegral Y := hIntY
    let _ : IsProper π := hProperY
    let _ : SmoothOfRelativeDimension 2 π := hSmoothY
    let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let g := originalMarkedTowerDown T
    let M := originalMarkedTowerPlaneMarks T
    have hg' : g ≫ Proj.toSpecCoeff (grade k) = π := hg
    have hH' : H = LineBundleClass.pullback g (originalPlaneHyperplaneClass k) := hH
    let _ : IsDominant g := hDom
    let _ : IsProper g := hProperG
    have hOff : (I.support.compl : Set ↥Y).Nonempty :=
      actual_original_surface_off_finite_marks_nonempty π m hp distinct
    have hSupp : I.support ≠ ⊤ := by
      intro h
      obtain ⟨y,hy⟩ := hOff
      change y ∉ I.support at hy
      exact hy ((congrArg (fun U : TopologicalSpace.Closeds Y => y ∈ U) h).mpr
        (show y ∈ (⊤ : TopologicalSpace.Closeds Y) from Set.mem_univ y))
    let _ : IsIntegral X := I.isIntegral_blowup hSupp
    let _ : IsModification β := I.isModification_blowupToBase_of_irreducibleSpace hSupp
    let _ : IsProper β := I.isProper_blowupToBase_of_isLocallyNoetherian
    have hSplit (i : Fin (n+r)) :
        (∃ a : Fin n, i = Fin.castAdd r a) ∨ (∃ b : Fin r, i = Fin.natAdd n b) :=
      Fin.addCases (fun a => Or.inl ⟨a,rfl⟩) (fun b => Or.inr ⟨b,rfl⟩) i
    have hOld (a : Fin n) : ((J a).comap β).IsEffectiveCartier :=
      (hJ a).comap_of_isDominant β
    let J' : Fin (n+r) → X.IdealSheafData :=
      Fin.addCases (fun a => (J a).comap β) (fun b => (m b).ker.comap β)
    have hLeft (a : Fin n) : J' (Fin.castAdd r a) = (J a).comap β :=
      Fin.addCases_left a
    have hRight (b : Fin r) : J' (Fin.natAdd n b) = (m b).ker.comap β :=
      Fin.addCases_right b
    have hCart' (i : Fin (n+r)) : (J' i).IsEffectiveCartier := by
      rcases hSplit i with ⟨a,rfl⟩ | ⟨b,rfl⟩
      · rw [hLeft]
        exact hOld a
      · rw [hRight]
        exact hCart b
    have _ (b : Fin r) := (m b).isClosedImmersion_of_comp_eq_id (hp b)
    refine ⟨?_,?_,?_,?_,?_,J',hCart',?_,?_⟩
    · change (β ≫ g) ≫ Proj.toSpecCoeff (grade k) = β ≫ π
      rw [Category.assoc,hg']
    · change IsDominant (β ≫ g)
      infer_instance
    · change IsProper (β ≫ g)
      infer_instance
    · intro i
      change (Fin.addCases M (fun b => m b ≫ g) i) ≫ Proj.toSpecCoeff (grade k) =
        𝟙 (Spec (.of k))
      rcases hSplit i with ⟨a,rfl⟩ | ⟨b,rfl⟩
      · rw [Fin.addCases_left]
        exact hMarks a
      · rw [Fin.addCases_right,Category.assoc,hg']
        exact hp b
    · change LineBundleClass.pullback β H =
        LineBundleClass.pullback (β ≫ g) (originalPlaneHyperplaneClass k)
      rw [hH',LineBundleClass.pullback_comp]
    · intro i
      change mk (hCart' i).toInvertibleSheaf =
        (Fin.addCases (fun a => LineBundleClass.pullback β (E a))
          (fun b => (mk (hCart b).toInvertibleSheaf)⁻¹) i)⁻¹
      rcases hSplit i with ⟨a,rfl⟩ | ⟨b,rfl⟩
      · rw [Fin.addCases_left]
        have hCl : LineBundleClass.pullback β (mk (hJ a).toInvertibleSheaf) =
            mk (hOld a).toInvertibleSheaf :=
          (hJ a).pullback_mk_toInvertibleSheaf (hOld a)
        rw [hClass a,LineBundleClass.pullback_inv] at hCl
        exact (totalIdealClass_eq_of_eq (hCart' _) (hOld a) (hLeft a)).trans hCl.symm
      · rw [Fin.addCases_right,inv_inv]
        exact totalIdealClass_eq_of_eq (hCart' _) (hCart b) (hRight b)
    · intro i x hx
      change x ∈ ((J' i).support : Set X) at hx
      change g (β x) =
        ((Fin.addCases M (fun b => m b ≫ g) i :
          Spec (CommRingCat.of k) ⟶ originalPlane k) (⊥ : PrimeSpectrum k))
      rcases hSplit i with ⟨a,rfl⟩ | ⟨b,rfl⟩
      · rw [hLeft,support_comap] at hx
        rw [Fin.addCases_left]
        exact hSupport a (β x) hx
      · rw [hRight,support_comap] at hx
        change β x ∈ ((m b).ker.support : Set Y) at hx
        rw [Scheme.Hom.support_ker,(m b).isClosedEmbedding.isClosed_range.closure_eq] at hx
        obtain ⟨y,hy⟩ := hx
        rw [Fin.addCases_right]
        change g (β x) = g (m b (⊥ : PrimeSpectrum k))
        exact congrArg (fun z : Y => g z)
          (hy.symm.trans (congrArg (fun z : PrimeSpectrum k => m b z)
            (Subsingleton.elim _ _)))

end
end BiranII.JointOrdinary
