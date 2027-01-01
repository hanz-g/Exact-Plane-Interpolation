import EPIEllipticMarkedChartFlex

/-! Nine cubic monomials span. Every monomial used is either independent of the flex coordinate or has an extra vanishing factor in its variation. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}
variable {σ : PowerSeries S ≃ₐ[S] PowerSeries S} {t z a' b' : PowerSeries S}
variable (f : Flex A B)

theorem Flex.cubes (g : σ f.x = t*f.u) (k : σ f.y = t*f.v) (l : z ∣ σ f.z - t*f.w)
    (m : A*A*A ≤ U) (n : B*B*B ≤ V) (r : finrank S V = 9) :
    liftSpace U V σ (t*t*t) (X*z) = V := by
  have u (c : PowerSeries S) : c ∣ σ f.x - t*f.u := by rw [g,sub_self];exact dvd_zero _
  have v (c : PowerSeries S) : c ∣ σ f.y - t*f.v := by rw [k,sub_self];exact dvd_zero _
  have w := (f.j.same (by decide) f.flex.jet).positive (by decide)
  apply cube_full (lift_le ..) r
  · exact (((f.base.mul f.base).mul f.base).widen m n).occurs
      ((f.o.mul f.o).mul f.o)
      (defect_product (defect_product (u _) (u _)) (u _))
  · exact (((f.base.mul f.base).mul f.tangent).widen m n).occurs
      ((f.o.mul f.o).mul f.i)
      (defect_product (defect_product (u _) (u _)) (v _))
  · exact (((f.base.mul f.tangent).mul f.tangent).widen m n).occurs
      ((f.o.mul f.i).mul f.i)
      (defect_product (defect_product (u _) (v _)) (v _))
  · exact (((f.tangent.mul f.tangent).mul f.tangent).widen m n).occurs
      ((f.i.mul f.i).mul f.i)
      (defect_product (defect_product (v _) (v _)) (v _))
  · exact (((f.base.mul f.tangent).mul f.flex).widen m n).occurs
      ((f.o.mul f.i).mul f.j)
      (defect_gain (defect_product (u z) (v z)) l
        ((f.o.mul f.i).positive (by decide)) w)
  · exact (((f.tangent.mul f.tangent).mul f.flex).widen m n).occurs
      ((f.i.mul f.i).mul f.j)
      (defect_gain (defect_product (v z) (v z)) l
        ((f.i.mul f.i).positive (by decide)) w)
  · exact (((f.base.mul f.flex).mul f.flex).widen m n).occurs
      ((f.o.mul f.j).mul f.j)
      (defect_gain (defect_product (u z) l) l
        ((f.o.mul f.j).positive (by decide)) w)
  · exact (((f.tangent.mul f.flex).mul f.flex).widen m n).occurs
      ((f.i.mul f.j).mul f.j)
      (defect_gain (defect_product (v z) l) l
        ((f.i.mul f.j).positive (by decide)) w)
  · exact (((f.flex.mul f.flex).mul f.flex).widen m n).occurs
      ((f.j.mul f.j).mul f.j)
      (defect_gain (defect_product l l) l
        ((f.j.mul f.j).positive (by decide)) w)

end
end EPI.Elliptic.MarkedChart
