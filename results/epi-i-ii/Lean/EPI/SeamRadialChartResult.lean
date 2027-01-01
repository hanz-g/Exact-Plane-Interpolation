import EPI.SeamRadialChartSmooth
import EPI.SeamRadialChartDivisor

/-! Smooth and proper marked surface over the very same formal solution with all twenty radial charts and the actual exceptional equations. -/
namespace EPI.Incidence.Coble.RadialChart
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open TauCeti.AlgebraicGeometry
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {i k : Fin 2} {j l : Ten}
open EPIOneMarkedRees EPI.PolynomialJet EPI.Incidence.Coble.Cusp Image
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.Normal
variable {K : Type u} [Field K] {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K} {q s : H 2 (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y s}
variable {W₀ : Ten → Fin 2 → PowerSeries K}
theorem flat_surface (d : Separated W) : Flat (BlowCenter.family W) := by
  have := surface_smooth d
  have := SmoothOfRelativeDimension.smooth 2 (BlowCenter.family W)
  infer_instance

def Charts (W : Ten → Fin 2 → R) : Prop :=
  Presented W ∧ SmoothOfRelativeDimension 2 (BlowCenter.family W) ∧
  Flat (BlowCenter.family W) ∧ ∃ d : Separated W, ∃ U : Neighborhoods W,
    (∀ x : Surface W, x ∈ Set.range (plain W) ∨ ∃ j i, x ∈ Set.range (entry d (U j) i)) ∧
    ∀ j i, IsOpenImmersion (entry d (U j) i) ∧
      entry d (U j) i ≫ down W = within (U j) i ≫
        Spec.map (CommRingCat.ofHom (radial (W j) i)) ≫ front R ∧
      (BlowCenter.exceptional W).comap (entry d (U j) i) =
        sheaf (Ideal.span {radius (U j) i})

theorem charts [IsNoetherianRing R] (d : Separated W) : Charts W :=
  ⟨present d,surface_smooth d,flat_surface d,d,chooseAll d,covering d _,
    fun j i => ⟨entry_open d (chooseAll d j) i,entry_down _ _ _,entry_exceptional _ _ _⟩⟩

open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk

theorem geometric_charts [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : LocalDisk.Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        MarkedPlane W ∧ Charts W := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a,b⟩ := geometric_plane e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a,b,charts b.1⟩

theorem complex_charts :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : LocalDisk.Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        MarkedPlane W ∧ Charts W := geometric_charts _

end
end EPI.Incidence.Coble.RadialChart
