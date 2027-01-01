import EPIPaperIScalarGenericPoleEquation
import EPIPaperIActualNativeConormalLocalFrameAtFieldPoint

/-! Use one local generator near the pole for all tensor powers, including the mixed section. -/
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
variable {W : Y.Opens} (e : Γ(M₀.obj,W)) (h : M₀.obj.nonvanishingLocus e = W)

def atGenerator {A : Y.Modules} [SheafOfModules.isInvertible Y A]
    (g : Γ(A,W)) (hg : A.nonvanishingLocus g = W) : LineFrame A W where
  section₀ := g
  frame Z i := by
    have k : Z ≤ A.nonvanishingLocus (A.presheaf.map i.op g) := by
      rw [Scheme.Modules.nonvanishingLocus_map,hg]
      exact le_inf le_rfl (leOfHom i)
    exact ⟨injective_smul_of_le_nonvanishingLocus k,surjective_smul_of_le_nonvanishingLocus k⟩

def atCube : LineFrame (M₀.objTensorPow 3).obj W :=
  atGenerator (tensorPowSection e 3)
    ((nonvanishingLocus_tensorPowSection e (by decide : 0 < (3:ℕ))).trans h)

theorem localPoleValues (r s t : Γ(Y,W))
    (hr : r • e = M₀.obj.presheaf.map W.leTop.op z)
    (hs : s • tensorPowSection e 2 = (M₀.objTensorPow 2).obj.presheaf.map W.leTop.op a)
    (ht : t • tensorPowSection e 3 = (M₀.objTensorPow 3).obj.presheaf.map W.leTop.op d) :
    let f := atCube M₀ e h
    let v := poleNet M₀ z a d
    (atGenerator e h).read z = r ∧ f.read (v 0) = r^3 ∧
      f.read (v 1) = r*s ∧ f.read (v 2) = t := by
  refine ⟨(LineFrame.read_eq _ _ _).mpr hr.symm,?_,?_,(LineFrame.read_eq _ _ _).mpr ht.symm⟩
  · apply (LineFrame.read_eq _ _ _).mpr
    change (M₀.objTensorPow 3).obj.presheaf.map W.leTop.op (tensorPowSection z 3) =
      r^3 • tensorPowSection e 3
    rw [map_tensorPowSection,← hr,tensorPowSection_smul]
  · apply (LineFrame.read_eq _ _ _).mpr
    change (M₀.objTensorPow 3).obj.presheaf.map W.leTop.op (tmulRight M₀.obj a z) =
      (r*s) • tensorPowSection e 3
    refine (Scheme.Modules.map_tmulRight M₀.obj W.leTop a z).trans ?_
    rw [← hr,← hs,tmulRight_smul,_root_.map_smul,smul_smul,mul_comm]
    rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
