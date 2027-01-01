import BiranIIOriginalFiniteTwoStageSignedEuler
import BiranIINativeCofinalLineOfficialInvertible
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic

/-! Actual Picard classes of the same original twice-marked plane,
with a uniform choice of all actual exceptional Cartier ideal classes.
The signed Euler theorem is consumed at nonnegative orders; it
computes the literal class Euler characteristic, not just the numbers
of unrelated chosen representatives. This will feed the actual Chow
pairing; it does not assert nefness. -/
namespace BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.OriginalPlaneNonnegativeEulerInputs
open BiranII.OriginalFiniteTwoStageSignedEuler
open BiranII.NativeCofinalLineOfficialInvertible EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
attribute [local instance] MvPolynomial.gradedAlgebra

def originalPlaneHyperplaneClass (k : Type u) [Field k] : LineBundleClass (originalPlane k) :=
  let Q := Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) 1
  mk (⟨Q,actual_native_cofinal_line_isInvertible Q
    (actual_original_plane_nonnegative_cofinal k 1)⟩ : InvertibleSheaf (originalPlane k))

theorem actual_original_plane_twist_class (k : Type u) [Field k] (d : ℕ) :
    let Q := Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) (d : ℤ)
    mk (⟨Q,actual_native_cofinal_line_isInvertible Q
      (actual_original_plane_nonnegative_cofinal k d)⟩ : InvertibleSheaf (originalPlane k)) =
      originalPlaneHyperplaneClass k ^ (d : ℤ) := by
  let G := EPIPaperI.ActualPlaneChartZero.grade k
  let xs₀ : Fin 3 → MvPolynomial (Fin 3) k := MvPolynomial.X
  have hCov₀ : (⨆ i, Proj.basicOpen G (xs₀ i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G xs₀ (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  let xs : ULift.{u} (Fin 3) → MvPolynomial (Fin 3) k := fun i => xs₀ i.down
  have hx (i : ULift.{u} (Fin 3)) : xs i ∈ G 1 :=
    MvPolynomial.X_mem_homogeneousSubmodule i.down
  have hCov : (⨆ i, Proj.basicOpen G (xs i)) = ⊤ :=
    top_unique (hCov₀.ge.trans (iSup_le (fun i => le_iSup
      (fun j : ULift.{u} (Fin 3) => Proj.basicOpen G (xs j)) (ULift.up i))))
  exact Proj.lineBundleClass_twistingSheaf_eq_zpow xs hx hCov (d : ℤ)

variable {k : Type u} [Field k] {ι : Type w} [Fintype ι] {ρ : Type z} [Fintype ρ]

def originalFiniteTwoStageTotalClass
    (p : ι → k × k)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hCart₁ : ∀ i, (((originalPointX₀ (p i).1 (p i).2).ker).comap
      (originalFiniteProjectiveCenter p).blowupToBase).IsEffectiveCartier)
    (hCart₂ : ∀ r, ((q r).ker.comap
      (⨅ b, (q b).ker : (originalFiniteProjectiveCenter p).blowup.IdealSheafData).blowupToBase).IsEffectiveCartier)
    (d : ℕ) (nV : ι → ℕ) (nH : ρ → ℕ) :
    LineBundleClass (⨅ b, (q b).ker : (originalFiniteProjectiveCenter p).blowup.IdealSheafData).blowup :=
  let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
  let I₂ : (originalFiniteProjectiveCenter p).blowup.IdealSheafData := ⨅ b, (q b).ker
  let β₂ := I₂.blowupToBase
  LineBundleClass.pullback (β₂ ≫ β₁) (originalPlaneHyperplaneClass k) ^ (d : ℤ) *
    (∏ i, LineBundleClass.pullback β₂ (mk (hCart₁ i).toInvertibleSheaf) ^ (nV i : ℤ)) *
    (∏ r, mk (hCart₂ r).toInvertibleSheaf ^ (nH r : ℤ))

theorem actual_original_finite_two_stage_total_class_euler [CharZero k]
    (p : ι → k × k) (hp : Function.Injective p)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let X₁ := (originalFiniteProjectiveCenter p).blowup
    let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
    let I₂ : X₁.IdealSheafData := ⨅ r, (q r).ker
    let X₂ := I₂.blowup
    let β₂ := I₂.blowupToBase
    let _ : X₂.Over (Spec (CommRingCat.of k)) := ⟨β₂ ≫ originalGlobalFirstGround p⟩
    ∃ (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β₁).IsEffectiveCartier)
      (hCart₂ : ∀ r, ((q r).ker.comap β₂).IsEffectiveCartier),
      ∀ (d : ℕ) (nV : ι → ℕ) (nH : ρ → ℕ),
        2 * LineBundleClass.eulerCharBelow k
          (originalFiniteTwoStageTotalClass p q hCart₁ hCart₂ d nV nH) 3 =
          ((d : ℤ)+2)*((d : ℤ)+1) -
            (∑ i, (nV i : ℤ)*((nV i : ℤ)+1)) -
            ∑ r, (nH r : ℤ)*((nH r : ℤ)+1) := by
  classical
  intro X₁ β₁ I₂ X₂ β₂ ov
  let _ : X₂.Over (Spec (CommRingCat.of k)) := ov
  have hz := actual_original_finite_two_stage_signed_euler p hp q hq hDistinct
    0 (fun _ => (0 : ℤ)) (by intro i; omega) (fun _ => (0 : ℤ)) (by intro i; omega)
  dsimp only [signedResult] at hz
  obtain ⟨hCart₁,_M₁,hCart₂,_M₂,_⟩ := hz
  refine ⟨hCart₁,hCart₂,?_⟩
  intro d nV nH
  have hs := actual_original_finite_two_stage_signed_euler p hp q hq hDistinct d
    (fun i => (nV i : ℤ)) (by intro i; omega) (fun r => (nH r : ℤ)) (by intro r; omega)
  dsimp only [signedResult] at hs
  obtain ⟨_hCart₁',M₁,_hCart₂',M₂,hM₁,hM₂,_,_,_,_,_,_,_,hχ₂⟩ := hs
  let L₁ : InvertibleSheaf X₁ := M₁
  let L₂ : InvertibleSheaf X₂ := M₂
  let E₁ (i : ι) : LineBundleClass X₁ := mk (hCart₁ i).toInvertibleSheaf
  let E₂ (r : ρ) : LineBundleClass X₂ := mk (hCart₂ r).toInvertibleSheaf
  let Q : InvertibleSheaf (originalPlane k) :=
    ⟨Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) (d : ℤ),
      actual_native_cofinal_line_isInvertible _ (actual_original_plane_nonnegative_cofinal k d)⟩
  have hM₁₀ : mk L₁ = LineBundleClass.pullback β₁ (mk Q) *
      ∏ i, E₁ i ^ (nV i : ℤ) := hM₁
  have hQ : mk Q = originalPlaneHyperplaneClass k ^ (d : ℤ) :=
    actual_original_plane_twist_class k d
  have hM₁' : mk L₁ = LineBundleClass.pullback β₁ (originalPlaneHyperplaneClass k ^ (d : ℤ)) *
      ∏ i, E₁ i ^ (nV i : ℤ) :=
    hM₁₀.trans (congrArg (fun Q' : LineBundleClass (originalPlane k) =>
      LineBundleClass.pullback β₁ Q' * ∏ i, E₁ i ^ (nV i : ℤ)) hQ)
  have hP : LineBundleClass.pullback β₂ (∏ i, E₁ i ^ (nV i : ℤ)) =
      ∏ i, LineBundleClass.pullback β₂ (E₁ i ^ (nV i : ℤ)) :=
    map_prod (LineBundleClass.pullbackHom β₂) (fun i => E₁ i ^ (nV i : ℤ)) Finset.univ
  have hM₂₀ : mk L₂ = LineBundleClass.pullback β₂ (mk L₁) *
      ∏ r, E₂ r ^ (nH r : ℤ) := hM₂
  have hM₂' : mk L₂ = originalFiniteTwoStageTotalClass p q hCart₁ hCart₂ d nV nH := by
    change mk L₂ = LineBundleClass.pullback (β₂ ≫ β₁) (originalPlaneHyperplaneClass k) ^ (d : ℤ) *
      (∏ i, LineBundleClass.pullback β₂ (E₁ i) ^ (nV i : ℤ)) *
      ∏ r, E₂ r ^ (nH r : ℤ)
    rw [hM₂₀,hM₁',LineBundleClass.pullback_mul,hP]
    simp only [LineBundleClass.pullback_zpow,LineBundleClass.pullback_comp]
  have hEuler : LineBundleClass.eulerCharBelow k (mk L₂) 3 =
      Scheme.Modules.eulerCharBelow k X₂ L₂.obj 3 :=
    LineBundleClass.eulerCharBelow_mk k L₂ 3
  have hNat : 2 * (d+2).choose 2 = (d+2)*(d+1) :=
    (Nat.two_mul_choose_two (d+2)).trans
      (congrArg (fun x : ℕ => (d+2)*x) (by omega))
  have hChoose : (2 : ℤ) * ((d+2).choose 2 : ℤ) = ((d : ℤ)+2)*((d : ℤ)+1) := by
    exact_mod_cast hNat
  have h : 2 * Scheme.Modules.eulerCharBelow k X₂ L₂.obj 3 =
      2 * ((d+2).choose 2 : ℤ) -
        (∑ i, (nV i : ℤ)*((nV i : ℤ)+1)) -
        ∑ r, (nH r : ℤ)*((nH r : ℤ)+1) := hχ₂ 1
  rw [hChoose] at h
  exact (congrArg (fun C : LineBundleClass X₂ => 2 * LineBundleClass.eulerCharBelow k C 3)
    hM₂'.symm).trans ((congrArg (fun x : ℤ => 2*x) hEuler).trans h)

end
end BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
