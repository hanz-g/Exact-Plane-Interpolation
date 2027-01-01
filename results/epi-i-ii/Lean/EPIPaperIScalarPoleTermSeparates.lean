import EPIPaperICommonApplicationUnitAtActualOrigin

/-! On an integral component on which the degree-one pole section survives, the centred second pole never disappears. -/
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




theorem LineFrame.read_zero_global {U : X.Opens} (f : LineFrame T U) :
    f.read 0 = 0 := by
  unfold LineFrame.read
  rw [_root_.map_zero (T.presheaf.map U.leTop.op).hom,_root_.map_zero]

theorem pole_cancellation [IsIntegral X] (V : Y.Opens)
    (e : Γ(M₀.obj,V)) (h : M₀.obj.nonvanishingLocus e = V)
    (r s : Γ(Y,V)) (k : (atGenerator e h).read z = r)
    (hr : q.pullbackSections M₀.obj ⊤ z ≠ 0)
    (v : (I.support : Set X) ⊆ (q ⁻¹ᵁ V : X.Opens))
    (zero : p.residue v (q.app V r) = 0) (nz : p.residue v (q.app V s) ≠ 0)
    (b : Γ(Y,V)) : q.app V (r*s-b*r^3) ≠ 0 := by
  have n : Nonempty (q ⁻¹ᵁ V) := ⟨⟨p.x (IsLocalRing.closedPoint K),p.full v (by trivial)⟩⟩
  let _ := n
  have r0 : q.app V r ≠ 0 := by
    intro g
    apply hr
    apply (LineFrame.read_injective (L:=(InvertibleSheaf.pullback q).obj M₀)
      ((atGenerator e h).onPreimage q) n)
    refine (LineFrame.onPreimage_read q (atGenerator e h) z).trans ?_
    rw [k,g]
    exact (LineFrame.read_zero_global _).symm
  rw [show r*s-b*r^3 = r*(s-b*r^2) by ring,map_mul]
  apply mul_ne_zero r0
  intro l
  have f := congrArg (p.residue v) l
  rw [map_sub,map_mul,map_pow,map_sub,map_mul,map_pow,zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,sub_zero,map_zero] at f
  exact nz f

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
