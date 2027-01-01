import EPIEllipticMarkedChartRecover

/-! Recover an auxiliary system by multiplying by a unit from the complementary line in degree six. The two cross products have degree at most ten. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}
variable {σ : PowerSeries S ≃ₐ[S] PowerSeries S} {t z a' b' : PowerSeries S}
variable {C D : Submodule S (PowerSeries S)}

def Complement (B V : Submodule S (PowerSeries S)) : Prop :=
  ∃ h : PowerSeries S, IsUnit h ∧ ∀ b ∈ B, h*b ∈ V

theorem Recovered.cross (r : Recovered U V σ t) (w : IsUnit t)
    (p : SeparatedAt (U*A)) (c : Complement B V) (g : Pair A B a b) (k : Pair A B x y) :
    σ x * b = σ a * y := by
  obtain ⟨h,hh,j⟩ := c
  obtain ⟨f,s,m⟩ := r _ (j _ g.right)
  obtain ⟨l,u,n⟩ := r _ (j _ k.right)
  have e : f*x = l*a := by
    apply (s.mul k).unique _ p
    rw [show h*b*y = h*y*b by ring]
    exact u.mul g
  have d := congrArg σ e
  rw [map_mul,map_mul,m,n] at d
  exact (w.mul hh).mul_right_inj.mp (by
    calc
      t*h*(σ x*b) = t*(h*b)*σ x := by ring
      _ = t*(h*y)*σ a := d
      _ = t*h*(σ a*y) := by ring)

end
end EPI.Elliptic.MarkedChart
