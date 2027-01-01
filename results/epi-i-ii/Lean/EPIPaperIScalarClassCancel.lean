import EPIPaperIScalarClassMultiply

/-! Recover the unknown factor of a product by canceling a degree-two pencil in the jet algebra. The global comparison on the larger bundle is used with the product frame. -/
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

variable {U : X.Opens} {T : X.Modules}

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}
variable {F : Type*} [NormedField F] [CompleteSpace F] [CharZero F] [IsUltrametricDist F]
    [Algebra F S] {q p A B : Fˣ} {G R : LineBundleClass X} (u : FrameUnits S)
variable {c u} (hq : ‖(q:F)‖ < 1)
variable [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [ConnectedSpace X] (r : c.HasRankAtEleven u) {e : ℕ}

include hq r

theorem LineAtlas.ClassImage.remove (g : c.ClassImage u q p G A 2)
    (k : c.ClassImage u q p (G*R) (A*B) (d+2)) (v : 2 ≤ d) (l : d ≤ 6) :
    c.ClassImage u q p R B d := by
  obtain ⟨H,f,s,h,y⟩ := g.witness
  obtain ⟨J,b,_,j,_⟩ := k.witness
  obtain ⟨T,z⟩ := LineBundleClass.mk_surjective R
  obtain ⟨t⟩ := quotient_frame (R:=T) (H:=H) (J:=J) f b (by rw [h,z,j])
  obtain ⟨w,m⟩ := k.choose (J:=H.tensorProduct T) (f.mulLine t)
    (by rw [LineBundleClass.mk_tensorProduct,h,z])
  have a := window_product S (r:=11) u.φ (c.tensor_read (H:=H) (J:=T) f t)
    (show s.val*(s⁻¹*w).val = w.val by simp)
  rw [y] at a
  have x := k.degree
  rw [LineBundleClass.eulerDegree_mul_of_smooth,g.degree] at x
  exact LineAtlas.class_image (H:=T) hq r t z (by omega) (by omega) (by omega) (s⁻¹*w)
    (short_cancel hq S v l (a.trans m))

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
