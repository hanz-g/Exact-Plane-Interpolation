import BiranIIOriginalFirstSelectedFormalHigherWeightIncrement

/-! Arbitrary nonnegative weights on the exact same original finite vertical mask and chosen formal l. True DVR-linear higher cohomology equivalences compose over the actual finite weight sum, from the original zero-weight line D. No new marked label or global vanishing assumption. -/
namespace BiranII.OriginalFirstSelectedFormalHigherFromZero
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalFirstSelectedFormalExceptionalTrace BiranII.NativeFormalExceptionalFiniteHOneIncrement
open BiranII.NativeOldWeightedLineShift BiranII.OriginalFirstSelectedFormalHigherWeightIncrement
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.OriginalFirstPrebaseExceptionalLabelKernel
open BiranII.OriginalFirstPrebaseExceptionalWeightedTrace BiranII.NativeRationalPointFrameChoice
open BiranII.OriginalFirstSelectedFormalTotalWeightedSquare BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalSelectedFormalBranchFlat BiranII.OriginalFirstWeightedVerticalGlobalAtlas
open BiranII.RegularPrincipalIdealOpenCover
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open EPI.ActualSiteTensorSection BiranII.NativeCofinalSiteTensorFrame
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
variable {R : Type u} [CommRing R] [Algebra k R]
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "qe" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)
local notation "tau" => (Spec.map (CommRingCat.ofHom qe))
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "oldMark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)


local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_first_selected_formal_higher_from_zero
    (t : R) (E : (Spec (CommRingCat.of R)).Opens)
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    (hl : (l ≫ E.ι) ≫ mu t = tau)
    (sV : Finset ι) (nV : ι → ℕ)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEt : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))) (d : ℕ) :
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let _X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let T := pullback pE l
    let rT := pullback.snd pE l
    let pZ : T ⟶ Zb := (pullback.fst pE l ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t)
    let toY : T ⟶ Y := pZ ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    let JV : (Zb).IdealSheafData := ∏ a ∈ sV, (((oldMark a).ker).comap proj) ^ nV a
    let D := (Scheme.Modules.pullback toY).obj D₀
    let Q := siteTensor D ((Scheme.Modules.pullback pZ).obj JV.sheaf)
    FormalHigherWeightStep k rT D Q d := by
  classical
  intro X₀ pX X' pE T rT pZ toY JV D Q
  let _ : T.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨rT⟩
  let J : ι → (Zb).IdealSheafData := fun a => (oldMark a).ker.comap proj
  let L (w : ι → ℕ) : T.Modules :=
    siteTensor D ((Scheme.Modules.pullback pZ).obj (∏ a ∈ sV, J a ^ w a).sheaf)
  let P (w : ι → ℕ) : Prop := Nonempty (Cohomology (L w) (d+2) ≃ₗ[PowerSeries k] Cohomology D (d+2))
  let Jzero : (Zb).IdealSheafData := ∏ a ∈ sV, J a ^ (0 : ℕ)
  have hJ1 : Jzero = (1 : (Zb).IdealSheafData) := by
    simp only [Jzero,pow_zero,Finset.prod_const_one]
  have hJ : Jzero = (⊤ : (Zb).IdealSheafData) :=
    hJ1.trans Scheme.IdealSheafData.one_eq_top
  have eJ : Jzero.sheaf ≅ SheafOfModules.unit (Zb).ringCatSheaf := by
    rw [hJ]
    exact asIso (⊤ : (Zb).IdealSheafData).sheafι
  let eUnit : (Scheme.Modules.pullback pZ).obj Jzero.sheaf ≅ SheafOfModules.unit T.ringCatSheaf :=
    (Scheme.Modules.pullback pZ).mapIso eJ ≪≫ EPI.ActualPullbackOpenFrame.pullbackUnitIso pZ
  let eZero : L (fun _ => 0) ≅ D :=
    TauCeti.SheafOfModules.tensorProductCongrRight T.sheaf (M := D) eUnit ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoRight T.sheaf D
  have hZero : P (fun _ => 0) :=
    ⟨cohomologyBaseLinearEquivOfIso (PowerSeries k) eZero (d+2)⟩
  have hStep (w : ι → ℕ) (i : ι) (hi : i ∈ sV) (hOld : P w) :
      P (fun a => w a + if a = i then 1 else 0) := by
    have hI' := actual_original_first_selected_formal_higher_weight_increment
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E l hl sV w D₀ hD₀
      i hi (coord i) (hKer i) (hEt i) d
    change FormalHigherWeightStep k rT (L w) (L (fun a => w a + if a = i then 1 else 0)) d at hI'
    obtain ⟨eStep⟩ := hI'
    obtain ⟨eOld⟩ := hOld
    exact ⟨eStep.trans eOld⟩
  have go : ∀ n : ℕ, ∀ w : ι → ℕ, (∑ a ∈ sV, w a) = n → P w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hn
      by_cases hz : ∀ a ∈ sV, w a = 0
      · have hEq : (∏ a ∈ sV, J a ^ w a) = Jzero := by
          change (∏ a ∈ sV, J a ^ w a) = ∏ a ∈ sV, J a ^ (0 : ℕ)
          apply Finset.prod_congr rfl
          intro a ha
          rw [hz a ha]
        have hL : L w = L (fun _ => 0) :=
          congrArg (fun K : (Zb).IdealSheafData =>
            siteTensor D ((Scheme.Modules.pullback pZ).obj K.sheaf)) hEq
        change Nonempty (Cohomology (L w) (d+2) ≃ₗ[PowerSeries k] Cohomology D (d+2))
        rw [hL]
        exact hZero
      · obtain ⟨i, hi⟩ := not_forall.mp hz
        have hiV : i ∈ sV := by
          by_contra hN
          exact hi (fun h => False.elim (hN h))
        have hni : w i ≠ 0 := fun h => hi (fun _ => h)
        let w' : ι → ℕ := fun a => if a = i then w a - 1 else w a
        have hw : (fun a => w' a + if a = i then 1 else 0) = w := by
          funext a
          by_cases he : a = i
          · subst a
            simp only [w',ite_eq_left rfl]
            exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hni)
          · simp only [w',ite_eq_right he,Nat.add_zero]
        have hsum : (∑ a ∈ sV, w a) = (∑ a ∈ sV, w' a) + 1 := by
          calc
            _ = ∑ a ∈ sV, (w' a + if a = i then 1 else 0) :=
              congrArg (fun u : ι → ℕ => ∑ a ∈ sV, u a) hw.symm
            _ = _ := by
              rw [Finset.sum_add_distrib]
              simp [hiV]
        have hlt : (∑ a ∈ sV, w' a) < n := by omega
        have hP := ih (∑ a ∈ sV, w' a) hlt w' rfl
        rw [← hw]
        exact hStep w' i hiV hP
  exact go (∑ a ∈ sV, nV a) nV rfl

end
end BiranII.OriginalFirstSelectedFormalHigherFromZero
