import EPI.SeamMarkedPlaneEtale

/-! Actual affine neighborhoods of one entire section avoiding the remaining nine. -/
namespace EPI.Incidence.Coble.ProjectiveMarks
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {j k : Ten}
abbrev LocalRing (L : Window W j) := Localization.Away L.mask

def localMap (L : Window W j) : Polys R →+* LocalRing L := algebraMap _ _

def basic (L : Window W j) : SpecOf (LocalRing L) ⟶ SpecOf (Polys R) :=
  Spec.map (CommRingCat.ofHom (localMap L))

instance basic_open (L : Window W j) : IsOpenImmersion (basic L) := by
  unfold basic localMap LocalRing
  infer_instance

def around (L : Window W j) : SpecOf (LocalRing L) ⟶ Plane R := basic L ≫ front R

instance around_open (L : Window W j) : IsOpenImmersion (around L) := by
  unfold around
  infer_instance

theorem range_basic (L : Window W j) :
    (basic L).opensRange = PrimeSpectrum.basicOpen L.mask :=
  Scheme.Hom.opensRange_localizationAway (R:=CommRingCat.of (Polys R)) L.mask

theorem hits_iff (L : Window W j) (x : SpecOf R) :
    markedPoint (W k) x ∈ Set.range (around L) ↔ k = j := by
  have eq : markedPoint (W k) x ∈ Set.range (around L) ↔
      atMark (W k) x ∈ (basic L).opensRange := by
    constructor
    · rintro ⟨y,t⟩
      exact ⟨y,(front R).isOpenEmbedding.injective t⟩
    rintro ⟨y,t⟩
    exact ⟨y,congrArg (front R) t⟩
  rw [eq,range_basic]
  change MvPolynomial.eval (W k) L.mask ∉ x.asIdeal ↔ _
  by_cases e : k = j
  · rw [e,L.one]
    exact iff_of_true (fun t => x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ t isUnit_one)) rfl
  rw [L.zero _ e]
  exact iff_of_false (fun t => t x.asIdeal.zero_mem) e

theorem local_equations (L : Window W j) (d : Separated W) :
    (coordinates ((centre W).comap (front R))).map (localMap L) =
      (generators (W j)).map (localMap L) := by
  rw [all_equations d]
  exact restrict_ideal L _ (IsLocalization.Away.algebraMap_isUnit L.mask)

end
end EPI.Incidence.Coble.ProjectiveMarks
