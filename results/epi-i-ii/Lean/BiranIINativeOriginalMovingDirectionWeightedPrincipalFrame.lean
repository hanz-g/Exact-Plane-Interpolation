import BiranIINativeOriginalMovingDirectionPrincipalChart
import EPI.PlaneBlowupNative
import TauCeti.AlgebraicGeometry.IdealSheaf.Tilde
import Mathlib.RingTheory.Ideal.IsPrincipal

/-! On the same native selected pivot of a finite properly marked plane,
the genuine base separator is a unit and kills every other marked ideal
after extension. The actual selected radius generates the mapped
weighted ideal. Its affine ideal MODULE has a frame, not merely a
finite rank or a prescribed isomorphism. -/
namespace BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open EPIOneMarkedRees EPIOneMarkedRees.Overlap.Fractions
open EPI.Incidence.Coble.PlaneBlowup
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open scoped BigOperators AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k]

abbrev NativeSelectedCutRing (p : k × k) (i : Fin 2) (s : R k) :=
  DirectionPrincipalChart p i (nativeCoeff p i s)

abbrev nativeSelectedCutBaseCoeff (p : k × k) (i : Fin 2) (s : R k) :
    R k →+* NativeSelectedCutRing p i s :=
  (localizedDirectionCoefficient p i (nativeCoeff p i s)).comp (nativeCoeff p i)

abbrev nativeSelectedCutRadius (p : k × k) (i : Fin 2) (s : R k) :
    NativeSelectedCutRing p i s :=
  nativeSelectedCutBaseCoeff p i s (markedGenerator p i)

private theorem nativeChartDomain (p : k × k) (i : Fin 2) :
    IsDomain (NativeChart p i) :=
  Function.Injective.isDomain
    (EPI.Incidence.Coble.PlaneBlowup.polynomialChart p i).symm.toRingHom
    (EPI.Incidence.Coble.PlaneBlowup.polynomialChart p i).symm.injective

private theorem nativeSeparatorNonzero (p : k × k) (i : Fin 2) (s : R k) (hs : s ≠ 0) :
    nativeCoeff p i s ≠ 0 := by
  intro h
  exact hs (native_injective p i (h.trans (map_zero (nativeCoeff p i)).symm))

/-- Keep the localization typeclass search on the rigid ring A, never
on the full homogeneous localization expression. -/
private theorem awayDomainOfNonzero {A : Type u} [CommRing A] (hA : IsDomain A)
    (a : A) (ha : a ≠ 0) : IsDomain (Localization.Away a) := by
  let _ : IsDomain A := hA
  have hS : Submonoid.powers a ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors ha
  exact IsLocalization.isDomain_localization hS

private theorem awayCoefficientInj {A : Type u} [CommRing A] (hA : IsDomain A)
    (a : A) (ha : a ≠ 0) : Function.Injective (algebraMap A (Localization.Away a)) := by
  let _ : IsDomain A := hA
  have hS : Submonoid.powers a ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors ha
  exact IsLocalization.injective (M := Submonoid.powers a) (Localization.Away a) hS

theorem actual_native_selected_cut_domain (p : k × k) (i : Fin 2) (s : R k)
    (hs : s ≠ 0) : IsDomain (NativeSelectedCutRing p i s) :=
  awayDomainOfNonzero (A := NativeChart p i) (nativeChartDomain p i)
    (nativeCoeff p i s) (nativeSeparatorNonzero p i s hs)

theorem actual_native_selected_cut_base_coeff_injective (p : k × k) (i : Fin 2)
    (s : R k) (hs : s ≠ 0) : Function.Injective (nativeSelectedCutBaseCoeff p i s) := by
  have hg : Function.Injective (localizedDirectionCoefficient p i (nativeCoeff p i s)) :=
    awayCoefficientInj (A := NativeChart p i) (nativeChartDomain p i)
      (nativeCoeff p i s) (nativeSeparatorNonzero p i s hs)
  exact hg.comp (native_injective p i)

theorem actual_native_selected_cut_radius_nonzero (p : k × k) (i : Fin 2)
    (s : R k) (hs : s ≠ 0) : nativeSelectedCutRadius p i s ≠ 0 := by
  intro h
  exact (markedGenerator_prime p i).ne_zero
    (actual_native_selected_cut_base_coeff_injective p i s hs
      (h.trans (map_zero (nativeSelectedCutBaseCoeff p i s)).symm))

theorem actual_native_selected_cut_single_ideal_principal
    (p : k × k) (i : Fin 2) (s : R k) :
    (markedIdeal p).map (nativeSelectedCutBaseCoeff p i s) =
      Ideal.span ({nativeSelectedCutRadius p i s} : Set (NativeSelectedCutRing p i s)) := by
  let c := nativeSelectedCutBaseCoeff p i s
  let g := localizedDirectionCoefficient p i (nativeCoeff p i s)
  apply le_antisymm
  · change (Ideal.span (Set.range (markedGenerator p))).map c ≤
      Ideal.span ({nativeSelectedCutRadius p i s} : Set (NativeSelectedCutRing p i s))
    rw [Ideal.map_span,Ideal.span_le]
    rintro y ⟨f,⟨a,rfl⟩,rfl⟩
    have ha : a = i ∨ a = i.rev := by
      fin_cases i <;> fin_cases a <;> decide
    rcases ha with rfl | rfl
    · exact Ideal.subset_span (Set.mem_singleton _)
    · have hr := congrArg g (EPI.Incidence.Coble.PlaneBlowup.ratio p i)
      exact Ideal.mem_span_singleton'.mpr
        ⟨g (EPI.Incidence.Coble.PlaneBlowup.slope p i),
          (mul_comm _ _).trans ((map_mul g _ _).symm.trans hr)⟩
  · apply Ideal.span_le.mpr
    intro y hy
    have hy' : y = nativeSelectedCutRadius p i s := Set.mem_singleton_iff.mp hy
    rw [hy']
    exact Ideal.mem_map_of_mem c (markedGenerator_mem p i)

variable {ι : Type w} [Fintype ι]

/-- Literal image of every original proper weight at the chosen cutoff.
The separator belongs to the other original marked ideals, as returned
by the actual finite ordered separator selector. -/
theorem actual_native_selected_cut_weighted_ideal_principal
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k)
    (hOther : ∀ b : ι, b ≠ j → s ∈ markedIdeal (p b))
    (w : ι → ℕ) :
    (∏ b, markedIdeal (p b) ^ w b).map (nativeSelectedCutBaseCoeff (p j) i s) =
      Ideal.span ({(nativeSelectedCutRadius (p j) i s) ^ w j} :
        Set (NativeSelectedCutRing (p j) i s)) := by
  classical
  let c := nativeSelectedCutBaseCoeff (p j) i s
  have hUnit : IsUnit (c s) :=
    IsLocalization.Away.algebraMap_isUnit (S := NativeSelectedCutRing (p j) i s)
      (nativeCoeff (p j) i s)
  have hTop (b : ι) (hb : b ≠ j) : (markedIdeal (p b)).map c = ⊤ :=
    ((markedIdeal (p b)).map c).eq_top_of_isUnit_mem
      (Ideal.mem_map_of_mem c (hOther b hb)) hUnit
  change (Ideal.mapHom c) (∏ b, markedIdeal (p b) ^ w b) = _
  rw [map_prod]
  change (∏ b, (markedIdeal (p b) ^ w b).map c) = _
  simp only [Ideal.map_pow]
  calc
    _ = ((markedIdeal (p j)).map c) ^ w j := by
      apply Finset.prod_eq_single_of_mem j (Finset.mem_univ j)
      intro b _ hb
      rw [hTop b hb,← Ideal.one_eq_top,one_pow]
    _ = _ := by
      rw [actual_native_selected_cut_single_ideal_principal (p j) i s,Ideal.span_singleton_pow]

private theorem principalAffineIdealFrame {S : Type u} [CommRing S] [IsDomain S]
    (x : S) (hx : x ≠ 0) :
    Nonempty ((ofIdealTop ((Ideal.span ({x} : Set S)).map
      (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom)).sheaf ≅
      SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf) := by
  let J : Ideal S := Ideal.span ({x} : Set S)
  let e : S ≃ₗ[S] J := LinearEquiv.toSpanNonzeroSingleton S S x hx
  exact ⟨(ofIdealTopSheafIsoTilde (R := CommRingCat.of S) J) ≪≫
    (tilde.functor (CommRingCat.of S)).mapIso e.symm.toModuleIso ≪≫
      (tildeSelf (R := CommRingCat.of S))⟩

/-- The actual extended weighted ideal sheaf on the same affine cut
admits a native rank-one frame. The selected radius is nonzero even if
its original weight is zero. -/
theorem actual_native_selected_cut_weighted_ideal_frame
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k) (hs : s ≠ 0)
    (hOther : ∀ b : ι, b ≠ j → s ∈ markedIdeal (p b)) (w : ι → ℕ) :
    let T := NativeSelectedCutRing (p j) i s
    let J := (∏ b, markedIdeal (p b)^w b).map (nativeSelectedCutBaseCoeff (p j) i s)
    Nonempty ((ofIdealTop (J.map (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom)).sheaf ≅
      SheafOfModules.unit (Spec (CommRingCat.of T)).ringCatSheaf) := by
  let _ : IsDomain (NativeSelectedCutRing (p j) i s) :=
    actual_native_selected_cut_domain (p j) i s hs
  dsimp only
  rw [actual_native_selected_cut_weighted_ideal_principal p j i s hOther w]
  exact principalAffineIdealFrame _ (pow_ne_zero _ (actual_native_selected_cut_radius_nonzero (p j) i s hs))

end
end BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
