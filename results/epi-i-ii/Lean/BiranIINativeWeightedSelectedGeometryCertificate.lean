import BiranIINativeIsoUniversalQuotientLift
import BiranIINativeClosedIdealLineExact

/-! A proof-carrying interface for the actual original selected weighted
B_i line and its genuine selected E_i evaluation marks. Every field
refers to the specified scheme/module/morphism; this does not choose
a replacement model or assert derived cohomology. It allows the later
derived comparison to use already checked ordinary geometry without
re-elaborating the whole original Rees construction. -/
namespace BiranII.NativeWeightedSelectedGeometryCertificate
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeIsoUniversalQuotientLift
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

structure NativeWeightedSelectedGeometry
    {k : Type u} [Field k] {B E : Scheme.{u}}
    (rB : B ⟶ Spec (CommRingCat.of k)) (rE : E ⟶ Spec (CommRingCat.of k))
    (p : B ⟶ E) (M : B.Modules) (Q : E.Modules)
    (I : E.IdealSheafData) {ι : Type v} (s : Finset ι) (J : ι → E.IdealSheafData) (n : ι → ℕ) : Prop where
  overGround : p ≫ rE = rB
  integralSource : IsIntegral B
  integralPlane : IsIntegral E
  lineFrames : HasNativeCofinalFrames M
  planeFrames : HasNativeCofinalFrames Q
  exactPushforward : ∀ (row : ShortComplex B.Modules), row.ShortExact →
    Nonempty (row.X₁ ≅ M) → (row.map (pushforward p)).ShortExact
  lineImage : Nonempty ((pushforward p).obj M ≅ siteTensor Q I.sheaf)
  idealProduct : I = (∏ a ∈ s, J a ^ n a)
  marksDisjoint : Pairwise (fun a b => Disjoint ((J a).support : Set ↥E) ((J b).support : Set ↥E))
  planeQuotientLift : NativeUniversalQuotientLift Q

end
end BiranII.NativeWeightedSelectedGeometryCertificate
