import EPIEllipticMarkedChartDefect

/-! Three paired sections at a flex with orders zero, one, three. The quadratic products exhaust the degree-six system once the coordinates agree. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}
variable {σ : PowerSeries S ≃ₐ[S] PowerSeries S} {t z a' b' : PowerSeries S}

structure Flex (A B : Submodule S (PowerSeries S)) where
  x : PowerSeries S
  y : PowerSeries S
  z : PowerSeries S
  u : PowerSeries S
  v : PowerSeries S
  w : PowerSeries S
  base : Pair A B x u
  tangent : Pair A B y v
  flex : Pair A B z w
  o : AtOrder 0 u
  i : AtOrder 1 v
  j : AtOrder 3 w

variable (f : Flex A B)

theorem Flex.squares (g : σ f.x = t*f.u) (k : σ f.y = t*f.v) (l : σ f.z = t*f.w)
    (m : A*A ≤ U) (n : B*B ≤ V) (r : finrank S V = 6) :
    liftSpace U V σ (t*t) 0 = V := by
  have u : 0 ∣ σ f.x - t*f.u := by rw [g,sub_self]
  have v : 0 ∣ σ f.y - t*f.v := by rw [k,sub_self]
  have w : 0 ∣ σ f.z - t*f.w := by rw [l,sub_self]
  apply square_full (lift_le ..) r
  · exact ((f.base.mul f.base).widen m n).occurs (f.o.mul f.o) (defect_product u u)
  · exact ((f.base.mul f.tangent).widen m n).occurs (f.o.mul f.i) (defect_product u v)
  · exact ((f.tangent.mul f.tangent).widen m n).occurs (f.i.mul f.i) (defect_product v v)
  · exact ((f.base.mul f.flex).widen m n).occurs (f.o.mul f.j) (defect_product u w)
  · exact ((f.tangent.mul f.flex).widen m n).occurs (f.i.mul f.j) (defect_product v w)
  · exact ((f.flex.mul f.flex).widen m n).occurs (f.j.mul f.j) (defect_product w w)

end
end EPI.Elliptic.MarkedChart
