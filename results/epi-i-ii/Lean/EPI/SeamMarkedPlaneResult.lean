import EPI.SeamMarkedPlaneSplit

/-! The projective plane, the ten moving sections and the two sets of normal equations on one and the same formal solution. -/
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
open EPIOneMarkedRees EPI.PolynomialJet EPI.Incidence.Coble.Cusp Image
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.Normal
variable {K : Type u} [Field K] {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K} {q s : H 2 (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y s}
variable {W₀ : Ten → Fin 2 → PowerSeries K}
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk

def MarkedPlane (W : Ten → Fin 2 → R) : Prop :=
  Separated W ∧ IsClosedImmersion (marks W) ∧
  IsFinite ((centre W).subschemeι ≫ base R) ∧ Etale ((centre W).subschemeι ≫ base R) ∧
  (∃ E : total 10 (SpecOf R) ≅ (centre W).subscheme,
    ∀ j, sectionOf (SpecOf R) j ≫ E.hom ≫ (centre W).subschemeι = markedPoint (W j)) ∧
  coordinates ((centre W).comap (front R)) = ⨅ j, generators (W j) ∧
  ∃ L : Neighborhoods W,
    (∀ z : Plane R, z ∈ outside W ∨ ∃ j, z ∈ Set.range (around (L j))) ∧
    ∀ j, (coordinates ((centre W).comap (front R))).map (localMap (L j)) =
      (generators (W j)).map (localMap (L j))

theorem assembled (d : Separated W) : MarkedPlane W :=
  ⟨d,marks_closed d,(finite_etale d).1,(finite_etale d).2,⟨tenSections d,ten_over d⟩,
    (all_equations d).trans (simultaneous W),chooseAll d,cover_plane d _,
    fun j => local_equations (chooseAll d j) d⟩

theorem geometric_plane [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : LocalDisk.Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧ MarkedPlane W := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,d,a⟩ := ProperBridge.geometric_complete e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,d,a,assembled (lifted c.toMarkChanges)⟩

theorem complex_plane :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : LocalDisk.Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧ MarkedPlane W :=
  geometric_plane _

end
end EPI.Incidence.Coble.ProjectiveMarks
