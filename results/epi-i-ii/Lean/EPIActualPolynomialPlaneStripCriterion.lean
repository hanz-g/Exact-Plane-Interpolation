import EPIActualPolynomialPlaneOrdinaryJoint
import EPIPaperIStripCriterion

/-! I, Theorem A and §9. The reduction is stated at the very same ten points as the ordinary
strict surface and its section equivalences. The one-sided strip inequalities remain a
mathematical input. -/
namespace EPI.ActualPolynomialPlaneOrdinaryHZeroAllSystems
open BiranII EPIShared.ActualAtSitesMatrix EPI.CobleVeryGeneralSystems
open EPI.CobleOriginalPlaneExactSquareEvaluation
open EPI.Ten EPI.Ten.Nagata EPI.TenSmall EPI.Sextic
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] [CharZero k] {p : Fin 10 → k × k} {d m r : ℕ}

theorem TenPointSystems.minimum (v : TenPointSystems k p) : VeryGeneral p :=
  ⟨v.2.1,fun n D => (v.2.2.1 n D).trans (planeDim_universal_eq_genericDim k n D)⟩

def EqualAnswer (p : Fin 10 → k × k) (d m r : ℕ) : Prop :=
  r = (d+2).choose 2 - 10*(m+1).choose 2 ∧
    ((d+2).choose 2 = 10*(m+1).choose 2 →
      ∃ e : Lower k (d+1) ≃ₗ[k] Targets k (orders m), e.toLinearMap = atSites (orders m) p (d+1))

theorem TenPointSystems.transfer (v : TenPointSystems k p)
    (h : planeDim (orders m) p (d+1) = (χ d m).toNat)
    (a : OrdinaryTenProfile k p d (orders m) r) : EqualAnswer p d m r := by
  have e : planeExact (orders m) p (d+1) := by rw [planeExact,h,χ_pospart,length_eq]
  have q := a.1.trans (v.minimum.minimum _ _).symm
  exact ⟨q.trans (original_ten_equal_planeExact_binomial p d m e),
    original_ten_equal_evaluation_iso_of_exact_chi_zero p d m e⟩

def StripAt (p : Fin 10 → k × k) : Prop :=
  ∀ d m : ℕ, Strip d m → planeDim (orders m) p (d+1) ≤ (χ d m).toNat

def FullAt (p : Fin 10 → k × k) : Prop :=
  ∀ d m : ℕ, planeDim (orders m) p (d+1) = (χ d m).toNat ∧
    ∀ r, OrdinaryTenProfile k p d (orders m) r → EqualAnswer p d m r

theorem TenPointSystems.criterion (v : TenPointSystems k p) :
    StripAt p ↔ FullAt p := by
  refine ⟨fun l => ?_,fun h d m _ => (h d m).1.le⟩
  have h : StripUpper := fun d m u => by rw [← v.minimum.minimum (orders m) (d+1)]; exact l d m u
  intro d m
  have q := (v.minimum.minimum _ _).trans (strip_iff_all.mp h d m)
  exact ⟨q,fun _ => v.transfer q⟩

theorem TenPointSystems.off_strip (v : TenPointSystems k p)
    (l : LadderTests) :
    StrictlyNef p (Real.sqrt 10) (fun _ => 1) ∧
    ∀ d m : ℕ, ¬ Strip d m → ∀ r,
      OrdinaryTenProfile k p d (orders m) r → EqualAnswer p d m r := by
  have a := cofinal_of_ladder l
  exact ⟨real_strict a v.minimum, fun _ _ z _ =>
    v.transfer (Nagata.off_strip a v.minimum z)⟩

theorem ordinary_surfaces_and_strip_criterion (k : Type u) [Field k] [CharZero k] :
    ∃ f : SystemIndex (Fin 10) → GenericMarkRing k (ι := Fin 10),
      (∀ j, f j ≠ 0) ∧
      Dense {x : PrimeSpectrum (GenericMarkRing k (ι := Fin 10)) |
        ∀ j, x ∈ PrimeSpectrum.basicOpen (f j)} ∧
      ∀ (L : Type u) [Field L] [CharZero L] (e : k →+* L) (p : Fin 10 → L × L),
        (∀ j, MvPolynomial.eval₂Hom e (components p) (f j) ≠ 0) →
        TenPointSystems L p ∧ (StripAt p ↔ FullAt p) ∧
        (LadderTests → StrictlyNef p (Real.sqrt 10) (fun _ => 1)) ∧
        ∀ R, EmptyTest R → ∀ d m : ℕ, 10*m^2 ≤ R → ¬ Strip d m → ∀ r,
          OrdinaryTenProfile L p d (orders m) r → EqualAnswer p d m r := by
  obtain ⟨f,hf,hd,h⟩ := original_very_general_ten_point_surfaces k
  refine ⟨f,hf,hd,?_⟩
  intro L _ _ e p hp
  have v := h L e p hp
  exact ⟨v,v.criterion,fun l => (v.off_strip l).1,
    fun _ t _ _ b z _ => v.transfer (finite_off_strip t v.minimum b z)⟩

end
end EPI.ActualPolynomialPlaneOrdinaryHZeroAllSystems
