import EPIPaperICommonCoordinateAtMark
import EPIPaperICommonFastModelMarkedNormalization
import EPIPaperICommonPoleSeriesRegularity

/-! I, §7.1. The four-point presentation gives precisely the localization used by the pole estimates. -/

namespace EPI.FastChain.Coordinate
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open IsLocalRing Polynomial
universe u
variable {K : Type u} [Field K] {R Z : Scheme.{u}}
    {ρ : R ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ R}

section
/-! I, §7.1. The localization used by the pole estimates removes precisely the three finite ends. -/
open Pole

theorem fiber_at (a : K) (y : line K) :
    X - C a ∈ y.asIdeal ↔ y = pt a (closedPoint K) := by
  have h : Set.range (pt a) = PrimeSpectrum.zeroLocus (RingHom.ker (evalRingHom a)) :=
    range_comap_of_surjective K _ (fun s => ⟨C s,eval_C⟩)
  have l : y ∈ Set.range (pt a) ↔ X - C a ∈ y.asIdeal := by
    rw [h,ker_evalRingHom]
    change Ideal.span {X - C a} ≤ y.asIdeal ↔ _
    rw [Ideal.span_le,Set.singleton_subset_iff]
    rfl
  rw [← l]
  exact ⟨fun ⟨x,hx⟩ => hx.symm.trans (congrArg (pt a) (Subsingleton.elim x _)),
    fun e => ⟨_,e.symm⟩⟩

def punctured (z : Fin 3 → K) : Spec (.of (OpenLine z)) ⟶ line K :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (OpenLine z)))

instance (z : Fin 3 → K) : IsOpenImmersion (punctured z) :=
  IsOpenImmersion.of_isLocalization (punctures z)

theorem range_punctured (z : Fin 3 → K) (y : line K) :
    y ∈ Set.range (punctured z) ↔ ∀ i, y ≠ pt (z i) (closedPoint K) := by
  change y ∈ Set.range (PrimeSpectrum.comap (algebraMap K[X] (OpenLine z))) ↔ _
  rw [PrimeSpectrum.localization_away_comap_range _ (punctures z)]
  change punctures z ∉ y.asIdeal ↔ _
  have : y.asIdeal.IsPrime := y.isPrime
  simp only [punctures,Ideal.IsPrime.prod_mem_iff,Finset.mem_univ,true_and,not_exists]
  exact forall_congr' fun x => not_congr (fiber_at _ _)
end

section
/-! I, §7.1. Nonzero distinct coordinates for the three finite ends, with the fourth at infinity. -/
open Pole EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}

/-- A single coordinate adapted to the four ordered branches and the mark. -/
structure Chart (D : FourPoint ρ p b) where
  j : line K ⟶ R
  openImmersion : IsOpenImmersion j
  ground : j ≫ ρ = base K
  zero : pt 0 ≫ j = p
  range : ∀ y, y ∈ Set.range j ↔ y ≠ D.q 3 (closedPoint K)
  z : Fin 3 → K
  attached : ∀ i, pt (z i) ≫ j = D.q i.castSucc
  different : Function.Injective z
  nonzero : ∀ i, z i ≠ 0

theorem situated (D : FourPoint ρ p b) (e : R ≅ projectiveLine K)
    (g : e.hom ≫ projectiveLine K ↘ Spec (.of K) = ρ) : Nonempty (Chart D) := by
  have m := (D.ends (p (closedPoint K))).mp D.inside
  obtain ⟨j,a,h,u,t⟩ := choose_coordinate e g D.mark (D.rational 3) (m 3)
  have hx (i : Fin 3) := (t _).mpr (D.separate i.castSucc 3 (Fin.castSucc_ne_last i))
  choose z w using fun i : Fin 3 => read_point j h (D.rational i.castSucc) (hx i)
  refine ⟨⟨j,a,h,u,t,z,w,?_,?_⟩⟩
  · intro i k r
    by_contra l
    apply D.separate i.castSucc k.castSucc (Fin.castSucc_injective _ |>.ne l)
    rw [← w,← w,r]
  intro i l
  apply m i.castSucc
  rw [← w,l,u]
end

section
/-! I, §7.1. The spectrum of the localization is the open of the contracted fibre outside the two nodes. -/
open Pole EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}
namespace Chart
variable (A : Chart D)

theorem in_ordinary (y : line K) :
    A.j y ∈ D.ν ⁻¹ᵁ D.O ↔ y ∈ Set.range (punctured A.z) := by
  have := A.openImmersion
  have h (i : Fin 3) : A.j (pt (A.z i) (closedPoint K)) = D.q i.castSucc (closedPoint K) :=
    congrArg (fun k : Spec (.of K) ⟶ R => k (closedPoint K)) (A.attached i)
  rw [D.ends,range_punctured]
  constructor
  · intro m i e
    exact m i.castSucc ((congrArg A.j e).trans (h i))
  intro m j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact (A.range _).mp ⟨y,rfl⟩
  rw [← h]
  exact A.j.injective.ne (m i)

theorem full_range :
    Set.range (punctured A.z ≫ A.j) = Set.range (D.ν ⁻¹ᵁ D.O).ι := by
  rw [Scheme.Opens.range_ι]
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact (A.in_ordinary _).mpr ⟨t,rfl⟩
  intro h
  obtain ⟨x,rfl⟩ := (A.range y).mpr ((D.ends _).mp h 3)
  obtain ⟨t,rfl⟩ := (A.in_ordinary _).mp h
  exact ⟨t,rfl⟩

def toLine : Spec (.of (OpenLine A.z)) ≅ (D.ν ⁻¹ᵁ D.O).toScheme :=
  let _ := A.openImmersion
  IsOpenImmersion.isoOfRangeEq _ _ A.full_range

def toOpen : Spec (.of (OpenLine A.z)) ≅ D.O.toScheme :=
  let _ := D.iso
  A.toLine ≪≫ asIso (D.ν ∣_ D.O)

@[reassoc]
theorem toOpen_ι : A.toOpen.hom ≫ D.O.ι = punctured A.z ≫ A.j ≫ D.ν := by
  have := A.openImmersion
  have e : A.toLine.hom ≫ (D.ν ⁻¹ᵁ D.O).ι = punctured A.z ≫ A.j :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ A.full_range
  change (A.toLine.hom ≫ (D.ν ∣_ D.O)) ≫ D.O.ι = _
  rw [Category.assoc,morphismRestrict_ι,← Category.assoc,e,Category.assoc]

end Chart
end

end
end EPI.FastChain.Coordinate
