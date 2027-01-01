import EPI.SeamMarkedPlaneOpens

/-! The complement of the centre and these ten affine opens cover the plane, with overlaps away from the centre. -/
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
abbrev Neighborhoods (W : Ten → Fin 2 → R) := ∀ j, Window W j

def chooseAll (d : Separated W) : Neighborhoods W := fun j => (windows d j).some

abbrev outside (W : Ten → Fin 2 → R) : (Plane R).Opens := (centre W).support.compl

theorem cut (L : Window W j) (d : Separated W) :
    ↑(centre W).support ∩ Set.range (around L) = Set.range (markedPoint (W j)) := by
  rw [support d]
  ext z
  rw [Set.mem_inter_iff,Set.mem_iUnion]
  constructor
  · rintro ⟨⟨k,x,rfl⟩,h⟩
    obtain rfl := (hits_iff L x).mp h
    exact Set.mem_range_self _
  rintro ⟨x,rfl⟩
  exact ⟨⟨j,Set.mem_range_self _⟩,(hits_iff L x).mpr rfl⟩

theorem cover_plane (d : Separated W) (L : Neighborhoods W) (z : Plane R) :
    z ∈ outside W ∨ ∃ j, z ∈ Set.range (around (L j)) := by
  by_cases k : z ∈ (centre W).support
  · have p : z ∈ (↑(centre W).support : Set (Plane R)) := k
    rw [support d,Set.mem_iUnion] at p
    obtain ⟨j,x,rfl⟩ := p
    exact .inr ⟨j,(hits_iff (L j) x).mpr rfl⟩
  exact .inl k

theorem cross_outside (d : Separated W) (L : Window W j) (M : Window W k) (t : j ≠ k) :
    Set.range (around L) ∩ Set.range (around M) ⊆ (outside W : Set (Plane R)) := by
  rintro z ⟨l,r⟩ h
  have p := (cut L d).le (show z ∈ _ from ⟨h,l⟩)
  obtain ⟨x,rfl⟩ := p
  exact t ((hits_iff M x).mp r)

end
end EPI.Incidence.Coble.ProjectiveMarks
