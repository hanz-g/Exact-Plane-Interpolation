import EPIEllipticMarkedChartCubicGaps

/-! Two spaces of germs are compared only through coefficients zero to ten. Higher products on the original curve will be used to recognize the zero series. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}
variable {σ : PowerSeries S ≃ₐ[S] PowerSeries S} {t z a' b' : PowerSeries S}

def SeparatedAt (A : Submodule S (PowerSeries S)) : Prop :=
  ∀ x ∈ A, project S 11 x = 0 → x = 0

structure Pair (A B : Submodule S (PowerSeries S)) (a b : PowerSeries S) : Prop where
  left : a ∈ A
  right : b ∈ B
  jet : project S 11 a = project S 11 b

theorem Pair.mul (h : Pair A B a b) (k : Pair U V x y) :
    Pair (A*U) (B*V) (a*x) (b*y) :=
  ⟨Submodule.mul_mem_mul h.left k.left,Submodule.mul_mem_mul h.right k.right,
    by rw [map_mul,map_mul,h.jet,k.jet]⟩

theorem Pair.widen (h : Pair A B a b) (l : A ≤ U) (r : B ≤ V) : Pair U V a b :=
  ⟨l h.left,r h.right,h.jet⟩

theorem Pair.unique (h : Pair A B a b) (k : Pair A B x b) (e : SeparatedAt A) : a = x :=
  sub_eq_zero.mp (e _ (A.sub_mem h.left k.left) (by rw [map_sub,h.jet,k.jet,sub_self]))

theorem Pair.unit (h : Pair A B a b) (k : IsUnit b) : IsUnit a :=
  order_zero.mp ((order_zero.mpr k).same (by decide) h.jet)

end
end EPI.Elliptic.MarkedChart
