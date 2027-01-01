import EPIPaperIScalarGenericOpen

/-! Fix a frame around the image of the closed point once for all the coordinates. Scalar action becomes multiplication on the original trait. -/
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
variable (i : (pullback q).obj (M₀.objTensorPow 3).obj ≅ (powerLine M 3).obj)
open Branch Lift
variable {R : Type u} [CommRing R] (β : R →+* K)
    (Q : Spec (.of R) ⟶ Y) (p : RationalSection K I)
    (eqn : p.x ≫ q = Spec.map (CommRingCat.ofHom β) ≫ Q)
variable (π : Y ⟶ Spec (.of R)) {W : Y.Opens} {A : Y.Modules}

structure OnTrait {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (Q : Spec (.of R) ⟶ Y) (A : Y.Modules) where
  domain : Y.Opens
  full : ⊤ ≤ Q ⁻¹ᵁ domain
  frame : LineFrame A domain

variable {Q} in
def OnTrait.read (B : OnTrait Q A) (s : Γ(A,⊤)) := traitValue Q B.full B.frame s

theorem on_trait [IsLocalRing R] (E : InvertibleSheaf Y) :
    Nonempty (OnTrait Q E.obj) := by
  obtain ⟨W,j,k⟩ := Scheme.Modules.exists_mem_trivialization E.obj (Q (IsLocalRing.closedPoint R))
  exact ⟨⟨W,(IsLocalRing.closed_point_mem_iff.mp k).ge,atGenerator
    (Scheme.Modules.trivializationGenerator E.obj j)
    (Scheme.Modules.nonvanishingLocus_trivializationGenerator j)⟩⟩

variable {Q}
theorem OnTrait.translate (k : Q ≫ π = 𝟙 _) (B : OnTrait Q A)
    (s t : Γ(A,⊤)) (r : R) :
    B.read (s - ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop) r • t) =
      B.read s - r * B.read t := by
  have a : B.frame.read (s - ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop) r • t) =
      B.frame.read s - openCoeff π B.domain r * B.frame.read t := by
    rw [show ∀ v, B.frame.read (s-v) = B.frame.read s - B.frame.read v from by
      intro v; simp [LineFrame.read],LineFrame.read_smul]
    rfl
  unfold read traitValue
  rw [a,map_sub,map_mul,section_coeff Q π k]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
