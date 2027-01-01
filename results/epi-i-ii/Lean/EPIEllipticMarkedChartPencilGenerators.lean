import EPIEllipticMarkedChartPencilOrder

/-! It suffices to check the inclusion on the original sections. The order of the target factor is a consequence even when the two marked points coincide. -/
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


variable {K : Type*} [Field K] [Algebra K S] {W : Type*} [AddCommGroup W] [Module K W]

theorem pencil_generators (F : W →ₗ[K] PowerSeries K) (σ : Dₛ ≃ₐ[S] Dₛ) (h : AtOrder i x)
    (m : finrank S (extendedLine S (LinearMap.range F)) = 2) (n : finrank S V = 2)
    (p : ∃ a, IsUnit (F a)) (q : ∃ b ∈ V, IsUnit b)
    (e : ∀ a, ∃ b ∈ V, x*σ (PowerSeries.map (algebraMap K S) (F a)) = y*b) :
    AtOrder i y := by
  obtain ⟨a,k⟩ := p
  refine pencil_order σ h m n
    ⟨_,Submodule.subset_span ⟨_,⟨a,rfl⟩,rfl⟩,k.map (PowerSeries.map (algebraMap K S))⟩ q ?_
  let L : Dₛ →ₗ[S] Dₛ := (LinearMap.mul S _ x).comp σ.toLinearMap
  let R := LinearMap.mul S Dₛ y
  have w : extendedLine S (LinearMap.range F) ≤ (V.map R).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    obtain ⟨b,v,t⟩ := e z
    exact ⟨b,v,t.symm⟩
  intro z g
  obtain ⟨b,v,t⟩ := w g
  exact ⟨b,v,t.symm⟩

end
end EPI.Elliptic.MarkedChart
