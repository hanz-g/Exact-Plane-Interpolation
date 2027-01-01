import EPIPaperICriticalProperRelativeTwistFrame
import TauCeti.AlgebraicGeometry.Modules.Stalk
import EPIPaperICommonNefJetGermCentre

/-! A frame over all subopens induces the corresponding free generator in the module stalk. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)

variable {w : Ten → ℝ} {U : Set (Ten → ℝ)}

open Scheme.IdealSheafData TopologicalSpace Order
open EPI.PolynomialJet Bridge
variable {X : Scheme.{u}} {I J : X.IdealSheafData}

open TauCeti.AlgebraicGeometry (SchemeWeilDivisor CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

open EPI.Ten.Nagata
variable {A : Div}
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open BiranII.OriginalSelectedPlaneHomogeneousSections
open EPI.CobleOriginalPlaneExactSquareEvaluation
open EPI.TenSmall EPI.Sextic
variable {d n : ℕ} {m : Ten → ℕ}
attribute [local instance] planeOver
open EPILinearEquivCokernelOfSquare
open EPI.Roster.Direct
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open BiranII.SelectedOriginalPlaneJetSite
variable (p : K × K)
attribute [local instance] mark_maximal chartAlgebra stalk_localizes
attribute [local instance] groundAt ground_tower
open EPIPaperI.CriticalProperRelativeTwistFrame


variable (M : X.Modules) {V : X.Opens} {x : X} (hx : x ∈ V) (s : Γ(M,V))

def frameMap : X.presheaf.stalk x →ₗ[X.presheaf.stalk x] M.presheaf.stalk x :=
  LinearMap.toSpanSingleton _ _ (M.presheaf.germ V x hx s)

theorem frame_germ (W : X.Opens) (l : W ≤ V) (y : x ∈ W) (b : Γ(X,W)) :
    frameMap M hx s (X.presheaf.germ W x y b) =
    M.presheaf.germ W x y (b • M.presheaf.map (homOfLE l).op s) := by
  rw [M.germ_smul,M.presheaf.germ_res_apply]
  rfl

theorem frame_bijective (f : ∀ (W : X.Opens) (l : W ≤ V),
    Function.Bijective (fun b : Γ(X,W) => b • M.presheaf.map (homOfLE l).op s)) :
    Function.Bijective (frameMap M hx s) := by
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro r h
    obtain ⟨W,l,y,b,rfl⟩ := X.presheaf.exists_le_germ_eq r hx
    rw [frame_germ M hx s W l y,← map_zero (M.presheaf.germ W x y).hom] at h
    obtain ⟨Z,z,j,k,r⟩ := M.presheaf.germ_eq x y y _ _ h
    rw [M.map_smul, map_zero (M.presheaf.map k.op).hom,← ConcreteCategory.comp_apply,← Functor.map_comp] at r
    have a : X.presheaf.map j.op b = 0 := by
      apply (f Z (leOfHom j |>.trans l)).1
      simp only [zero_smul]
      exact r
    rw [← X.presheaf.germ_res_apply j x z,a,map_zero (X.presheaf.germ Z x z).hom]
  intro u
  obtain ⟨W,l,y,b,rfl⟩ := M.presheaf.exists_le_germ_eq u hx
  obtain ⟨c,rfl⟩ := (f W l).2 b
  exact ⟨_,frame_germ M hx s W l y c⟩


end
end EPI.Incidence.Coble.GeometricNef
