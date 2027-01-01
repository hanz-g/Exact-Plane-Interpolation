import EPIPaperIBridgeComparisonPulledContraction
import TauCeti.CategoryTheory.Monoidal.Epi

/-! The induced arrow in a slow contact fiber is the old identification times the auxiliary trace -/
namespace EPI.Incidence.Coble.TwoWeights.BridgeComparison
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {X Y Z S C B : Scheme.{u}} {p : Y ⟶ X} {s : Z ⟶ Y} {b : Z ⟶ X}
    {v : B ⟶ X} {w : B ⟶ Y} {t : B ⟶ Z} {M N : X.Modules}
local notation "pb" => Scheme.Modules.pullback
variable {A : Y.Modules} (e : b = s ≫ p) (F : (pb p).obj M ⟶ A)
open MonoidalCategory
variable (J : X.IdealSheafData)
variable {L T : Y.Modules} (z : 𝟙_ Y.Modules ⟶ L)
    (m : L ⊗ T ≅ 𝟙_ Y.Modules)
open Functor.LaxMonoidal
variable {Q U R : Y.Modules} (f : Q ⟶ U)
open CategoryTheory.Limits
variable (g : Q ⟶ R) (w : T ⟶ 𝟙_ Y.Modules)
local notation "P" => Scheme.Modules.pullback s

theorem node_of_cross [Epi g] (x : 𝟙_ Y.Modules ⟶ Q) (q : Q ⟶ L)
    (zero : x ≫ g = 0) (a : R ⟶ U ⊗ L) (rel : g ≫ a = cross x f q)
    (n : (P).obj R ≅ (P).obj U) (old : (P).map f = (P).map g ≫ n.hom) :
    μ (P) R T ≫ (P).map (join m a) =
      evaluate n.hom ((P).map (contraction (x ≫ q) m) ≫ (pullbackObjUnitIso s).hom) := by
  have v : (P).map (x ≫ f) = 0 := by
    rw [Functor.map_comp,old,← Category.assoc,← Functor.map_comp,zero,Functor.map_zero,zero_comp]
  have d : (P).map (g ▷ T ≫ join m a) = (P).map (evaluate f (contraction (x ≫ q) m)) := by
    rw [join_pre,rel]
    exact join_cross m f s x q v
  apply (cancel_epi ((P).map g ▷ (P).obj T)).mp
  rw [μ_natural_left_assoc,← Functor.map_comp,d,evaluate_pull,
    evaluate_pre,old]

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
