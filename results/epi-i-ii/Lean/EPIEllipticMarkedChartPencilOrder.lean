import EPIPaperIScalarPlaneAffineFrame

/-! If the scaled images of two basepoint-free pencils of equal rank are nested in the formal disc, their two fixed factors are associates. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
local notation "Dₛ" => PowerSeries S
variable {A B u v : S} {x y z w : PowerSeries S}
open EPI.Elliptic.TateLine
variable {U V : Submodule S (PowerSeries S)} {i : ℕ}


theorem pencil_order (σ : Dₛ ≃ₐ[S] Dₛ) (h : AtOrder i x)
    (m : finrank S U = 2) (n : finrank S V = 2)
    (p : ∃ a ∈ U, IsUnit a) (q : ∃ b ∈ V, IsUnit b)
    (e : ∀ a ∈ U, ∃ b ∈ V, x*σ a = y*b) : AtOrder i y := by
  let _ : Module.Finite S U := Module.finite_of_finrank_pos (by omega)
  let _ : Module.Finite S V := Module.finite_of_finrank_pos (by omega)
  let L : Dₛ →ₗ[S] Dₛ := (LinearMap.mul S _ x).comp σ.toLinearMap
  let R := LinearMap.mul S Dₛ y
  have j : U.map L ≤ V.map R := by
    rintro _ ⟨a,t,rfl⟩
    obtain ⟨b,k,w⟩ := e a t
    exact ⟨b,k,w.symm⟩
  have f : Function.Injective L := fun _ _ t =>
    σ.injective (mul_left_cancel₀ h.ne_zero t)
  have r := (Submodule.equivMapOfInjective L f U).finrank_eq
  have d := Submodule.finrank_map_le R V
  have t := Submodule.eq_of_le_of_finrank_le j (by omega)
  obtain ⟨a,ha,u⟩ := p
  obtain ⟨b,hb,v⟩ := q
  obtain ⟨g,_,k⟩ := e a ha
  have s : y ∣ x := (u.map σ).dvd_mul_right.mp ⟨g,k⟩
  have w : R b ∈ U.map L := t.symm ▸ (show R b ∈ V.map R from ⟨b,hb,rfl⟩)
  obtain ⟨c,_,l⟩ := w
  have o : x ∣ y := v.dvd_mul_right.mp ⟨σ c,l.symm⟩
  obtain ⟨u,z⟩ := associated_of_dvd_dvd o s
  rw [← z,mul_comm]
  exact h.unit_mul u.isUnit

end
end EPI.Elliptic.MarkedChart
