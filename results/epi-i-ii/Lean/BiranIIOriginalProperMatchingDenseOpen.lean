import BiranIIOriginalProperMatchingAlongCurve

/-! The actual generic-fibre equality of Proposition 2.2 holds
on one dense open of the same base, not just at its generic point.
No additional rank or vanishing condition is supplied; the
neighbourhood comes from actual proper-flat semicontinuity. -/
namespace BiranII.OriginalProperMatchingDenseOpen
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalProperMatchingAlongCurve
open BiranII.NativeFlatFiberComparison BiranII.NativeProperSurfaceFibreHigherVanishing
open BiranII.NativeProperFlatLineFibreComparison
open BiranII.NativeProperFiniteUnionMatchingEuler BiranII.NativeBinaryCurveMatchingKernel
open BiranII.NativeFiniteUnionComponentCohomology
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] nativeClosedIdealActualGround

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of R))]

theorem actual_original_proper_matching_dense_open
    [IsProper (X ↘ Spec (CommRingCat.of R))] [RelativeDimensionLE 2 (X ↘ Spec (CommRingCat.of R))]
    [Flat (X ↘ Spec (CommRingCat.of R))]
    (M : X.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M)
    (p q : PrimeSpectrum R) (hGeneric : Dense ({p} : Set (PrimeSpectrum R)))
    (I J : (originalMatchingFibre (X := X) q).IdealSheafData)
    (hWhole : I ⊓ J = ⊥) (hTwo : betti M p 2 = 0)
    (hMatch :
      let _ : (originalMatchingFibre (X := X) q).Over (Spec (CommRingCat.of q.asIdeal.ResidueField)) :=
        ⟨pullback.snd (X ↘ Spec (CommRingCat.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)))⟩
      let V := originalMatchingFibreLine M q
      Module.finrank q.asIdeal.ResidueField
        (LinearMap.ker (nativeBinaryClosedLineDifference q.asIdeal.ResidueField I J V)) =
      Int.toNat
        (eulerCharBelow q.asIdeal.ResidueField I.subscheme ((Scheme.Modules.pullback I.subschemeι).obj V) 3 +
         eulerCharBelow q.asIdeal.ResidueField J.subscheme ((Scheme.Modules.pullback J.subschemeι).obj V) 3 -
         eulerCharBelow q.asIdeal.ResidueField (I ⊔ J).subscheme
           ((Scheme.Modules.pullback (I ⊔ J).subschemeι).obj V) 3)) :
    ∃ U : Opens (PrimeSpectrum R), p ∈ U ∧ Dense (U : Set (PrimeSpectrum R)) ∧
      ∀ s ∈ U, betti M s 2 = 0 ∧
        (let _ : (originalMatchingFibre (X := X) s).Over (Spec (CommRingCat.of s.asIdeal.ResidueField)) :=
          ⟨pullback.snd (X ↘ Spec (CommRingCat.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R s.asIdeal.ResidueField)))⟩
         Module.finrank s.asIdeal.ResidueField Γ(originalMatchingFibreLine M s,⊤) =
           Int.toNat (chi M s 3)) := by
  have hGenLe (s : PrimeSpectrum R) : p ≤ s :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr
      (specializes_iff_mem_closure.mpr (by
        rw [dense_iff_closure_eq.mp hGeneric]
        exact Set.mem_univ s))
  let _ : (originalMatchingFibre (X := X) p).Over (Spec (CommRingCat.of p.asIdeal.ResidueField)) :=
    ⟨pullback.snd (X ↘ Spec (CommRingCat.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))⟩
  have hP : betti M p 0 = Int.toNat (chi M p 3) :=
    (finrank_cohomology_zero_eq_finrank_globalSections p.asIdeal.ResidueField
      (originalMatchingFibreLine M p)).trans
      (actual_original_proper_matching_along_curve (R := R) (X := X)
        M hM p q (hGenLe q) I J hWhole hTwo hMatch)
  obtain ⟨_hFin,hSemi,hSpec,hConst⟩ :=
    actual_native_proper_flat_invertible_fibre_invariants (R := R) (X := X) M hM
  have hVan (s : PrimeSpectrum R) (n : ℕ) (hn : 3 ≤ n) :
      Subsingleton (Cohomology (originalMatchingFibreLine M s) n) :=
    (actual_native_proper_surface_fibre_higher_zero (R := R) (X := X) M hM s n hn).1
  obtain ⟨_hLoc,hχ⟩ := hConst 3 hVan
  let U₀ : Opens (PrimeSpectrum R) :=
    ⟨{s | betti M s 0 < betti M p 0 + 1},
      upperSemicontinuous_iff_isOpen_preimage.mp (hSemi 0) (betti M p 0 + 1)⟩
  let U₂ : Opens (PrimeSpectrum R) :=
    ⟨{s | betti M s 2 < 1},upperSemicontinuous_iff_isOpen_preimage.mp (hSemi 2) 1⟩
  let U := U₀ ⊓ U₂
  have hp₀ : p ∈ U₀ := Nat.lt_succ_self _
  have hp₂ : p ∈ U₂ := by
    change betti M p 2 < 1
    rw [hTwo]
    decide
  have hpU : p ∈ U := ⟨hp₀,hp₂⟩
  have hDenseU : Dense (U : Set (PrimeSpectrum R)) := hGeneric.mono (by
    intro s hs
    have hsp : s = p := Set.mem_singleton_iff.mp hs
    subst s
    exact hpU)
  refine ⟨U,hpU,hDenseU,fun s hs => ?_⟩
  have hs₀ : betti M s 0 < betti M p 0 + 1 := hs.1
  have hs₂ : betti M s 2 < 1 := hs.2
  have hEq₀ : betti M s 0 = betti M p 0 :=
    le_antisymm (Nat.le_of_lt_succ hs₀) (hSpec 0 p s (hGenLe s))
  refine ⟨by omega,?_⟩
  intro overS
  let _ : (originalMatchingFibre (X := X) s).Over (Spec (CommRingCat.of s.asIdeal.ResidueField)) := overS
  exact (finrank_cohomology_zero_eq_finrank_globalSections s.asIdeal.ResidueField
    (originalMatchingFibreLine M s)).symm.trans
      (hEq₀.trans (hP.trans (congrArg Int.toNat (hχ p s (hGenLe s)))))

end
end BiranII.OriginalProperMatchingDenseOpen
