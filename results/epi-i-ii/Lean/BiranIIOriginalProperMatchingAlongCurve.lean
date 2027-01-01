import BiranIINativeProperSurfaceFibreHigherVanishing
import BiranIINativeProperFlatLineFibreComparison
import BiranIINativeBinaryCurveMatchingKernel

/-! Paper II, Proposition 2.2 for the original proper flat surface family, without any
projectivity requirement. The central fibre is the actual schematic union of the two actual
closed components, with its actual native difference of restrictions. The general fibre and its
line are the literal opposite residue-field pullback of the same family. No supplied Euler
equality, semicontinuity, cohomology finiteness or rank-one frame is used. -/
namespace BiranII.OriginalProperMatchingAlongCurve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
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

abbrev originalMatchingFibre (p : PrimeSpectrum R) : Scheme.{u} :=
  pullback (X ↘ Spec (CommRingCat.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))

abbrev originalMatchingFibreLine (M : X.Modules) (p : PrimeSpectrum R) :
    (originalMatchingFibre (X := X) p).Modules :=
  (Scheme.Modules.pullback (pullback.fst (X ↘ Spec (CommRingCat.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M

/-- The actual assertion of Proposition 2.2 for an arbitrary proper
flat surface degeneration, including nonprojective families. The original matching
hypothesis is precisely the finrank of the kernel of the difference
of the two genuine restrictions; the original general h²=0
hypothesis is exactly the second cohomology finrank. -/
theorem actual_original_proper_matching_along_curve
    [IsProper (X ↘ Spec (CommRingCat.of R))] [RelativeDimensionLE 2 (X ↘ Spec (CommRingCat.of R))]
    [Flat (X ↘ Spec (CommRingCat.of R))]
    (M : X.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M)
    (p q : PrimeSpectrum R) (hpq : p ≤ q)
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
    let _ : (originalMatchingFibre (X := X) p).Over (Spec (CommRingCat.of p.asIdeal.ResidueField)) :=
      ⟨pullback.snd (X ↘ Spec (CommRingCat.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))⟩
    Module.finrank p.asIdeal.ResidueField Γ(originalMatchingFibreLine M p,⊤) =
      Int.toNat (chi M p 3) := by
  intro overP
  let _ : (originalMatchingFibre (X := X) p).Over (Spec (CommRingCat.of p.asIdeal.ResidueField)) := overP
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := hM
  let Z := originalMatchingFibre (X := X) q
  let V := originalMatchingFibreLine M q
  let _ : Z.Over (Spec (CommRingCat.of q.asIdeal.ResidueField)) :=
    ⟨pullback.snd (X ↘ Spec (CommRingCat.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)))⟩
  let _ : IsProper (Z ↘ Spec (CommRingCat.of q.asIdeal.ResidueField)) :=
    inferInstanceAs (IsProper (pullback.snd (X ↘ Spec (CommRingCat.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)))))
  have hV : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z V := inferInstance
  obtain ⟨_hFin,_hSemi,hSpec,hConst⟩ :=
    actual_native_proper_flat_invertible_fibre_invariants (R := R) (X := X) M hM
  have hVan (s : PrimeSpectrum R) (n : ℕ) (hn : 3 ≤ n) :
      Subsingleton (Cohomology (originalMatchingFibreLine M s) n) :=
    (actual_native_proper_surface_fibre_higher_zero (R := R) (X := X) M hM s n hn).1
  obtain ⟨_hConst,hχ⟩ := hConst 3 hVan
  obtain ⟨e,_he⟩ := actual_native_binary_closed_line_matching_kernel
    q.asIdeal.ResidueField I J V hWhole hV
  let J₀ : Unit → Z.IdealSheafData := fun _ => J
  have hDis : Pairwise (fun i j => J₀ i ⊔ J₀ j = ⊤) := by
    intro i j h
    exact (h (Subsingleton.elim _ _)).elim
  have hW : I ⊓ (⨅ i, J₀ i) = ⊥ := by
    change I ⊓ (⨅ _ : Unit,J) = ⊥
    simpa only [iInf_const] using hWhole
  have hE := actual_native_proper_finite_union_euler_of_vanishing
    q.asIdeal.ResidueField I J₀ hDis hW V hV 3 (hVan q 3 le_rfl)
  have hχQ : chi M q 3 =
      eulerCharBelow q.asIdeal.ResidueField I.subscheme ((Scheme.Modules.pullback I.subschemeι).obj V) 3 +
      eulerCharBelow q.asIdeal.ResidueField J.subscheme ((Scheme.Modules.pullback J.subschemeι).obj V) 3 -
      eulerCharBelow q.asIdeal.ResidueField (I ⊔ J).subscheme
        ((Scheme.Modules.pullback (I ⊔ J).subschemeι).obj V) 3 := by
    change eulerCharBelow q.asIdeal.ResidueField Z V 3 = _
    simpa only [J₀,Fintype.sum_unique] using hE
  have hKer : Module.finrank q.asIdeal.ResidueField (LinearMap.ker
      (nativeBinaryClosedLineDifference q.asIdeal.ResidueField I J V)) = Int.toNat (chi M q 3) := by
    rw [hχQ]
    exact hMatch
  have hUpper : betti M p 0 ≤ Int.toNat (chi M p 3) := by
    calc
      _ ≤ betti M q 0 := hSpec 0 p q hpq
      _ = Module.finrank q.asIdeal.ResidueField Γ(V,⊤) :=
        finrank_cohomology_zero_eq_finrank_globalSections q.asIdeal.ResidueField V
      _ = Module.finrank q.asIdeal.ResidueField
          (LinearMap.ker (nativeBinaryClosedLineDifference q.asIdeal.ResidueField I J V)) := e.finrank_eq
      _ = Int.toNat (chi M q 3) := hKer
      _ = Int.toNat (chi M p 3) := congrArg Int.toNat (hχ p q hpq).symm
  have hχP : chi M p 3 = (betti M p 0 : ℤ) - (betti M p 1 : ℤ) := by
    unfold chi
    rw [show (3 : ℕ) = 2 + 1 from rfl,eulerCharBelow_succ,eulerCharBelow_two]
    change (betti M p 0 : ℤ) - (betti M p 1 : ℤ) + (-1 : ℤ)^2 * (betti M p 2 : ℤ) = _
    rw [hTwo]
    norm_num
  have hLower : Int.toNat (chi M p 3) ≤ betti M p 0 := by omega
  exact (finrank_cohomology_zero_eq_finrank_globalSections p.asIdeal.ResidueField
    (originalMatchingFibreLine M p)).symm.trans (le_antisymm hUpper hLower)

end
end BiranII.OriginalProperMatchingAlongCurve
