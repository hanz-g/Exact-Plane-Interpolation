import EPIPaperIScalarNonvanishingFrame

/-! The distinguished pole chart is the locus where the original degree-one section generates. Its frame reads the three actual sections as one and the native power ratios. -/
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

def poleChartFrame (n : ℕ) (hn : 0 < n) :
    LineFrame (M₀.objTensorPow n).obj (M₀.obj.nonvanishingLocus z) :=
  onGenerator (tensorPowSection z n) (nonvanishingLocus_tensorPowSection z hn).ge

theorem poleChartFrame_read (n : ℕ) (hn : 0 < n) (s : Γ((M₀.objTensorPow n).obj,⊤)) :
    (poleChartFrame M₀ z n hn).read s = native_conormal_power_ratio M₀ z n hn s := by
  rw [LineFrame.read_eq]
  have h : (poleChartFrame M₀ z n hn).section₀ = native_conormal_power_frame M₀ z n :=
    map_tensorPowSection (M₀.obj.nonvanishingLocus z).leTop z n
  rw [h]
  exact (actual_native_conormal_power_ratio_spec M₀ z n hn s).symm

def poleNet : Fin 3 → Γ((M₀.objTensorPow 3).obj,⊤) :=
  ![tensorPowSection z 3,tmulRight M₀.obj a z,d]

theorem poleChartValues :
    let f := poleChartFrame M₀ z 3 (by decide)
    let v := poleNet M₀ z a d
    f.read (v 0) = 1 ∧ f.read (v 1) = native_conormal_power_ratio M₀ z 2 (by decide) a ∧
      f.read (v 2) = native_conormal_power_ratio M₀ z 3 (by decide) d := by
  dsimp only
  simp only [poleChartFrame_read]
  exact ⟨actual_native_conormal_power_ratio_one M₀ z _ (by decide),
    actual_native_conormal_power_ratio_prepend M₀ z 2 (by decide) a,rfl⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
