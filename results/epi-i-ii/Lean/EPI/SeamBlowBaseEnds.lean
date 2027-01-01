import EPI.SeamBlowBaseFiber

/-! Actual special and geometric generic fibres of the marked smoothing as blowups of the prescribed lists. -/
namespace EPI.Incidence.Coble.BlowBase
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.PlaneBase
open EPIOneMarkedRees EPI.PolynomialJet EPI.Incidence.Coble.Cusp Image
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.Normal
variable {K : Type u} [Field K] {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K} {q s : H 2 (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y s}
variable {W₀ : Ten → Fin 2 → PowerSeries K}
def specialList (e : FieldOfDefinition →+* K) : Ten → Fin 2 → K :=
  fun j => markCoordinate (site (point e) j)

def coordsOf {A : Type u} (v : Ten → A × A) : Ten → Fin 2 → A :=
  fun j => markCoordinate (v j)

abbrev central (e : FieldOfDefinition →+* K) := Surface (specialList e)

abbrev general {A : Type u} [Field A] (v : Ten → A × A) := Surface (coordsOf v)

theorem reduction [CharZero K] (m : ReesChange.MarkChanges V W₀) :
    Fiber W₀ PowerSeries.constantCoeff (specialList e) := by
  apply fiber PowerSeries.constantCoeff (ProjectiveMarks.lifted m)
  funext j
  exact (m.marks j).1

theorem extension [CharZero K] (m : ReesChange.MarkChanges V W₀) :
    Fiber W₀ (genericMap K) (coordsOf v₀) := by
  apply fiber (genericMap K) (ProjectiveMarks.lifted m)
  funext j
  exact (m.marks j).2

theorem special_iso [CharZero K] (m : ReesChange.MarkChanges V W₀) :
    ∃ e₀ : Surface (specialList e) ≅ pullback (BlowCenter.family W₀) (ofRing PowerSeries.constantCoeff),
      e₀.hom ≫ pullback.snd (BlowCenter.family W₀) (ofRing PowerSeries.constantCoeff) = BlowCenter.family (specialList e) := by
  obtain ⟨E,t,_⟩ := recover (W:=W₀) (U:=specialList e) (PowerSeries.constantCoeff (R:=K)) (reduction m)
  exact ⟨E,t⟩

theorem generic_iso [CharZero K] (m : ReesChange.MarkChanges V W₀) :
    ∃ eη : Surface (coordsOf v₀) ≅ pullback (BlowCenter.family W₀) (ofRing (genericMap K)),
      eη.hom ≫ pullback.snd (BlowCenter.family W₀) (ofRing (genericMap K)) = BlowCenter.family (coordsOf v₀) := by
  obtain ⟨E,t,_⟩ := recover (W:=W₀) (U:=coordsOf v₀) (genericMap K) (extension m)
  exact ⟨E,t⟩

end
end EPI.Incidence.Coble.BlowBase
