import EPIEllipticMarkedChartParameter

/-! The theta sections admitting a compatible partner modulo a prescribed defect form a linear space. Zero defect means equality of the whole germs. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}
variable {σ : PowerSeries S ≃ₐ[S] PowerSeries S} {t z a' b' : PowerSeries S}

def liftSpace (A B : Submodule S (PowerSeries S)) (σ : PowerSeries S ≃ₐ[S] PowerSeries S)
    (t z : PowerSeries S) : Submodule S (PowerSeries S) where
  carrier := {b | ∃ a, Pair A B a b ∧ z ∣ σ a - t * b}
  add_mem' := by
    rintro x y ⟨a,h,k⟩ ⟨b,f,g⟩
    refine ⟨a+b,⟨A.add_mem h.left f.left,B.add_mem h.right f.right,
      by rw [map_add,map_add,h.jet,f.jet]⟩,?_⟩
    rw [map_add,mul_add,add_sub_add_comm]
    exact dvd_add k g
  zero_mem' := ⟨0,⟨A.zero_mem,B.zero_mem,rfl⟩,by simp⟩
  smul_mem' := by
    rintro r x ⟨a,h,k⟩
    refine ⟨r • a,⟨A.smul_mem r h.left,B.smul_mem r h.right,
      by rw [_root_.map_smul,_root_.map_smul,h.jet]⟩,?_⟩
    rw [_root_.map_smul,mul_smul_comm,← smul_sub,Algebra.smul_def]
    exact dvd_mul_of_dvd_right k _

theorem lift_le (A B : Submodule S (PowerSeries S)) (σ : PowerSeries S ≃ₐ[S] PowerSeries S)
    (t z : PowerSeries S) : liftSpace A B σ t z ≤ B := by
  rintro _ ⟨_,h,_⟩
  exact h.right

theorem Pair.occurs (h : Pair A B a b) (p : AtOrder d b) (k : z ∣ σ a - t * b) :
    Occurs (liftSpace A B σ t z) d :=
  ⟨b,⟨a,h,k⟩,p⟩

theorem Pair.rigid (h : Pair A B a b) (w : SeparatedAt A) (j : liftSpace A B σ t z = B) :
    z ∣ σ a - t * b := by
  obtain ⟨x,k,r⟩ : b ∈ liftSpace A B σ t z := j.symm ▸ h.right
  rw [h.unique k w]
  exact r

end
end EPI.Elliptic.MarkedChart
