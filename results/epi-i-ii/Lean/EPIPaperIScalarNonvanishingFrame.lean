import EPIPaperIScalarPrimitivePoleTest
import EPIPaperIActualNativeConormalDegreeThreeChartCoordinates

/-! Use the given section itself as frame everywhere it generates. The comparison has leading coefficient exactly one. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
open Module
open EPI.Elliptic.MarkedCubic
variable {E H J : InvertibleSheaf X}
open TauCeti.AlgebraicGeometry
open EPI.NativeConormalRatio
variable {Y : Scheme.{u}} (q : X ⟶ Y) (M₀ : InvertibleSheaf Y)
    (z : Γ(M₀.obj,⊤))
    (a : Γ((M₀.objTensorPow 2).obj,⊤)) (d : Γ((M₀.objTensorPow 3).obj,⊤))

def onGenerator {A : X.Modules} [SheafOfModules.isInvertible X A]
    (s : Γ(A,⊤)) (h : U ≤ A.nonvanishingLocus s) : LineFrame A U where
  section₀ := A.presheaf.map U.leTop.op s
  frame Z i := by
    have k : Z ≤ A.nonvanishingLocus (A.presheaf.map i.op (A.presheaf.map U.leTop.op s)) := by
      rw [Scheme.Modules.nonvanishingLocus_map,Scheme.Modules.nonvanishingLocus_map]
      exact le_inf le_rfl (le_inf (leOfHom i) ((leOfHom i).trans h))
    exact ⟨injective_smul_of_le_nonvanishingLocus k,surjective_smul_of_le_nonvanishingLocus k⟩

theorem onGenerator_read {A : X.Modules} [SheafOfModules.isInvertible X A]
    (s : Γ(A,⊤)) (h : U ≤ A.nonvanishingLocus s) : (onGenerator s h).read s = 1 := by
  rw [LineFrame.read_eq,one_smul]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
