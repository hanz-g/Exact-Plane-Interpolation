import BiranIINativeCofinalLineStalkFlat
import TauCeti.AlgebraicGeometry.Cohomology.FiniteCover
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Loci

/-! II. Native line bundles on a flat family. Only degrees below
the size of a given affine cover of the total space need be checked
for finiteness. The fibre comparisons use the same actual pullbacks. -/
namespace BiranII.NativeFlatFiberComparison
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open BiranII.NativeCofinalLineStalkFlat BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  (M : X.Modules)

def betti (p : PrimeSpectrum R) (n : ℕ) : ℕ :=
  Module.finrank p.asIdeal.ResidueField
    (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) n)

def chi (p : PrimeSpectrum R) (n : ℕ) : ℤ :=
  eulerCharBelow p.asIdeal.ResidueField (pullback (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
    ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) n

variable [IsAffineHom (pullback.diagonal (terminal.from X))]
  {ι : Type u} [Fintype ι] [Nonempty ι] (U : ι → X.Opens)
  (hU : ∀ i, IsAffineOpen (U i)) (cover : ⨆ i, U i = ⊤)
  (frames : HasNativeCofinalFrames M)
  (fin : ∀ n < Fintype.card ι, Module.Finite R (Cohomology M n))
include hU cover frames fin

theorem finite_all : ∀ n, Module.Finite R (Cohomology M n) := by
  intro n
  rcases lt_or_ge n (Fintype.card ι) with e|e
  · exact fin n e
  let _ : M.IsQuasicoherent :=
    (actual_native_cofinal_line_finitePresentation_and_quasicoherent M frames).2
  have v : Finset.univ.sup U = ⊤ := by simpa [Finset.sup_eq_iSup] using cover
  let _ := subsingleton_cohomology_of_isAffineOpen_of_card_le M
    Finset.univ_nonempty U (fun i _ => hU i) v n (by simpa using e)
  infer_instance

variable [Flat (X ↘ Spec (.of R))] [IsNoetherianRing R] [CompactSpace X]

theorem native_fiber_comparison :
    (∀ n, UpperSemicontinuous fun p : PrimeSpectrum R => betti M p n) ∧
    (∀ n ≥ Fintype.card ι, IsLocallyConstant fun p : PrimeSpectrum R => chi M p n) := by
  let _ : M.IsQuasicoherent :=
    (actual_native_cofinal_line_finitePresentation_and_quasicoherent M frames).2
  have g := finite_all M U hU cover frames fin
  have f := actual_native_cofinal_line_stalk_flat_over_base R M frames
  refine ⟨TauCeti.AlgebraicGeometry.upperSemicontinuous_finrank_cohomology_fiber M f g,?_⟩
  intro n e
  refine TauCeti.AlgebraicGeometry.isLocallyConstant_eulerCharBelow_fiber_of_card_le
    M U ?_ cover f g (by simpa only [Nat.card_eq_fintype_card] using e)
  intro s hs
  rw [Finset.inf_eq_iInf]
  exact IsAffineOpen.biInf _ s.finite_toSet hs (fun i _ => hU i)

theorem native_specialization {p q : PrimeSpectrum R} (h : p ≤ q) :
    (∀ n, betti M p n ≤ betti M q n) ∧
    (∀ n ≥ Fintype.card ι, chi M p n = chi M q n) := by
  obtain ⟨b,e⟩ := native_fiber_comparison M U hU cover frames fin
  have z := (PrimeSpectrum.le_iff_specializes _ _).mp h
  constructor
  · intro n
    have a := upperSemicontinuous_iff_isOpen_preimage.mp (b n) (betti M q n+1)
    exact Nat.le_of_lt_succ (z.mem_open a (Nat.lt_succ_self _))
  intro n k
  have a := IsLocallyConstant.iff_isOpen_fiber.mp (e n k) (chi M q n)
  exact z.mem_open a (Set.mem_singleton _)

end
end BiranII.NativeFlatFiberComparison
