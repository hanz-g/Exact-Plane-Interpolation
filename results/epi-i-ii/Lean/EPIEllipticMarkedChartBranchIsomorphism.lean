import EPIEllipticMarkedChartLocalCoordinate

/-! Two immersed branches through the same smooth point differ by an automorphism of the entire formal disc. No separability assumption on the projection is needed. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
local notation "Dₛ" => PowerSeries S
variable {A B u v : S} {x y z w : PowerSeries S}


variable (σ : PowerSeries S ≃ₐ[S] PowerSeries S)

theorem coeff_fixed (a : S) : σ (C a) = C a := σ.commutes a

theorem centre_fixed (e : constantCoeff x = u) : constantCoeff (σ x) = u := by
  have h : X ∣ x - C u := by rw [X_dvd_iff,map_sub,constantCoeff_C,e,sub_self]
  have k := (Binary.image_variable σ).trans (map_dvd σ h)
  rwa [map_sub,coeff_fixed,X_dvd_iff,map_sub,constantCoeff_C,sub_eq_zero] at k

theorem Branch.move (h : Branch A B u v x y) : Branch A B u v (σ x) (σ y) := by
  refine ⟨?_,centre_fixed σ h.fst,centre_fixed σ h.snd⟩
  have e := h.eqn
  unfold Curve at e ⊢
  simpa only [map_add,map_mul,map_pow,coeff_fixed] using congrArg σ e

theorem match_coord (a : AtOrder 1 (x - C u)) (b : AtOrder 1 (z - C u)) :
    ∃ g : Dₛ ≃ₐ[S] Dₛ, g x = z := by
  obtain ⟨f,l⟩ := a.coordinate
  obtain ⟨g,k⟩ := b.coordinate
  let t := f.symm.trans g
  have n : t (x - C u) = z - C u := by rw [← l,← k];simp [t]
  rw [map_sub,coeff_fixed,sub_left_inj] at n
  exact ⟨t,n⟩

theorem Branch.matching (h : Branch A B u v x y) (k : Branch A B u v z w)
    (a : Immersed x y) (b : Immersed z w) (g : Regular A u v) :
    ∃ f : Dₛ ≃ₐ[S] Dₛ, f x = z ∧ f y = w := by
  rcases g with g|g
  · obtain ⟨f,p⟩ := match_coord (h.local_x a g) (k.local_x b g)
    have e := (h.move f).first k g
    rw [p,sub_self,zero_dvd_iff,sub_eq_zero] at e
    exact ⟨f,p,e⟩
  obtain ⟨f,p⟩ := match_coord (h.local_y a g) (k.local_y b g)
  have e := (h.move f).second k g
  rw [p,sub_self,zero_dvd_iff,sub_eq_zero] at e
  exact ⟨f,e,p⟩

end
end EPI.Elliptic.MarkedChart
