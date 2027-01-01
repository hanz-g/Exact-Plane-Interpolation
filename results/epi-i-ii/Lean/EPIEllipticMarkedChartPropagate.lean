import EPIEllipticMarkedChartCrossRatio

/-! One and the same change of parameter lifts all further systems. Each line bundle is allowed its own independent unit. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}
variable {σ : PowerSeries S ≃ₐ[S] PowerSeries S} {t z a' b' : PowerSeries S}
variable {C D : Submodule S (PowerSeries S)}

def JetsEqual (A B : Submodule S (PowerSeries S)) : Prop :=
  A.map (project S 11).toLinearMap = B.map (project S 11).toLinearMap

theorem JetsEqual.left (h : JetsEqual A B) (k : a ∈ A) : ∃ b, Pair A B a b := by
  have j : project S 11 a ∈ B.map (project S 11).toLinearMap := by
    rw [← h]
    exact ⟨_,k,rfl⟩
  obtain ⟨b,u,v⟩ := j
  exact ⟨b,k,u,Eq.symm v⟩

theorem JetsEqual.right (h : JetsEqual A B) (k : b ∈ B) : ∃ a, Pair A B a b := by
  obtain ⟨a,g,l,m⟩ := JetsEqual.left (A:=B) (B:=A) (Eq.symm h) k
  exact ⟨a,l,g,m.symm⟩

theorem Recovered.propagate (r : Recovered U V σ t) (w : IsUnit t)
    (p : SeparatedAt (U*A)) (c : Complement B V) (h : JetsEqual A B)
    (e : ∃ b ∈ B, IsUnit b) :
    ∃ d : (PowerSeries S)ˣ, ∀ x ∈ A, d.val * σ x ∈ B := by
  obtain ⟨b,k,j⟩ := e
  obtain ⟨a,g⟩ := h.right k
  obtain ⟨l,f⟩ := (g.unit j).map σ
  obtain ⟨s,m⟩ := j
  refine ⟨s*l⁻¹,fun x hx => ?_⟩
  obtain ⟨y,v⟩ := h.left hx
  have z : (s*l⁻¹).val * σ x = y := by
    apply l.isUnit.mul_right_inj.mp
    rw [← mul_assoc,show l.val * (s*l⁻¹).val = b by rw [← m,Units.val_mul,mul_left_comm,Units.mul_inv,mul_one],f,mul_comm b]
    exact r.cross w p c g v
  rw [z]
  exact v.right

end
end EPI.Elliptic.MarkedChart
