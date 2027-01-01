import EPIEllipticMarkedChartFaithful

/-! The lifted germs give a uniform inclusion of every finite jet window. The new parameter acts on the old one by composition. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}
variable {σ : PowerSeries S ≃ₐ[S] PowerSeries S} {t z a' b' : PowerSeries S}
variable {C D : Submodule S (PowerSeries S)}
variable {K : Type*} [Field K] [Algebra K S] {r : ℕ}
    {W : Type*} [AddCommGroup W] [Module K W] {φ : PowerSeries S →ₐ[S] PowerSeries S}
    {R T Z : Submodule K (PowerSeries K)}
open TateLine

variable {F : Type*} [Field F] [Algebra F S] {G : Submodule F (PowerSeries F)}

theorem jets_of_window (h : ProductTest.window S 11 φ t R = slice S 11 G) :
    JetsEqual (chart φ t R) (extendedLine S G) := by
  rw [JetsEqual,chart_slice,h,slice]

theorem pass_window (r : ℕ) (σ : PowerSeries S ≃ₐ[S] PowerSeries S)
    (h : ∀ x ∈ chart φ t R, z * σ x ∈ extendedLine S G) :
    ProductTest.window S r (σ.toAlgHom.comp φ) (z * σ t) R ≤ slice S r G := by
  rintro _ ⟨x,k,rfl⟩
  have j := h _ (chart_member.mpr ⟨x,k,rfl⟩)
  refine ⟨_,j,?_⟩
  change project S r (z * σ (t * φ x)) = project S r (z * σ t * σ (φ x))
  rw [map_mul σ,mul_assoc]

theorem pointed_comp (σ : PowerSeries S ≃ₐ[S] PowerSeries S) (m : X ∣ φ X) (n : φ X ∣ X) :
    X ∣ (σ.toAlgHom.comp φ) X ∧ (σ.toAlgHom.comp φ) X ∣ X := by
  have t := map_dvd σ (Binary.image_variable σ.symm)
  rw [AlgEquiv.apply_symm_apply] at t
  exact ⟨(Binary.image_variable σ).trans (map_dvd σ m),(map_dvd σ n).trans t⟩

end
end EPI.Elliptic.MarkedChart
