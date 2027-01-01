import EPIPaperIScalarThroughDivision

/-! The unique degree-one section controls the full subsystem through its point. The point may lie outside the contact chart. -/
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

theorem LineFrame.zero_of_one (b : LineFrame E.obj U) (d : finrank K Γ(E.obj,⊤) = 1)
    {s : Γ(E.obj,⊤)} (u : s ≠ 0)
    {R : Type*} [CommRing R] (ρ : Γ(X,U) →+* R) (h : ρ (b.read s) = 0)
    (y : Γ(E.obj,⊤)) : ρ (b.read y) = 0 := by
  obtain ⟨a,rfl⟩ := (finrank_eq_one_iff_of_ne_zero' s u).mp d y
  change ρ (b.read (baseRingToGlobalSections K X a • s)) = _
  rw [LineFrame.read_smul,map_mul,h,mul_zero]

theorem ThroughSection.at_point (f : LineFrame H.obj U) (b : LineFrame E.obj U)
    (d : finrank K Γ(E.obj,⊤) = 1) {t : Γ(E.obj,⊤)} (u : t ≠ 0)
    {R : Type*} [CommRing R] (ρ : Γ(X,U) →+* R) (h : ρ (b.read t) = 0)
    {s : Γ(E.obj,⊤)} {z : Γ(H.obj,⊤)} (w : ThroughSection E H s z) :
    ρ (f.read z) = 0 :=
  w.at_zero f b ρ (b.zero_of_one d u ρ h s)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
