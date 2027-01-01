import EPIPaperIScalarClassRank

/-! Multiplication on line bundle classes needs only the multiplication theorem on the theta side and the rank of the target on the original curve. -/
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

theorem LineAtlas.ClassImage.multiply (g : c.ClassImage u q p G A d)
    (k : c.ClassImage u q p R B e) (v : 0 < d+e) (l : d+e < 11)
    (t : shortImage S q p A d * shortImage S q p B e = shortImage S q p (A*B) (d+e)) :
    c.ClassImage u q p (G*R) (A*B) (d+e) := by
  obtain ⟨H,f,s,h,y⟩ := g.witness
  obtain ⟨J,b,z,j,w⟩ := k.witness
  have m : (H.tensorProduct J).eulerDegree K = ↑(d+e) := by
    rw [← LineBundleClass.eulerDegree_mk,LineBundleClass.mk_tensorProduct,h,j,
      LineBundleClass.eulerDegree_mul_of_smooth,g.degree,k.degree,Nat.cast_add]
  have a := window_product S (r:=11) u.φ (c.tensor_read (H:=H) (J:=J) f b)
    (show s.val*z.val = (s*z).val from rfl)
  rw [y,w,t] at a
  have o := r (H.tensorProduct J) (f.mulLine b) (s*z) (d+e) m v l
  let _ := Module.finite_of_finrank_pos (o.symm ▸ v : 0 < Module.finrank S (ProductTest.window S 11 u.φ (s*z).val (LinearMap.range (c.expand (f.mulLine b)))))
  refine ⟨by rw [LineBundleClass.eulerDegree_mul_of_smooth,g.degree,k.degree,Nat.cast_add],
    H.tensorProduct J,f.mulLine b,s*z,by rw [LineBundleClass.mk_tensorProduct,h,j],?_⟩
  exact (Submodule.eq_of_le_of_finrank_eq a ((slice_theta hq S v l p (A*B)).trans o.symm)).symm

theorem LineAtlas.ClassImage.by_pencil (g : c.ClassImage u q p G A 2)
    (k : c.ClassImage u q p R B d) (v : 3 ≤ d) (l : d ≤ 8) :
    c.ClassImage u q p (G*R) (A*B) (d+2) := by
  rw [Nat.add_comm]
  exact g.multiply hq r k (by omega) (by omega) (by rw [Nat.add_comm 2]; exact slice_pencil hq S v A B p)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
