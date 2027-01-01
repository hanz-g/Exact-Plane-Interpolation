import EPIEllipticMarkedChartPair

/-! The two lowest orders of a flex net fix a common affine coordinate after one formal change of parameter. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}
variable {σ : PowerSeries S ≃ₐ[S] PowerSeries S} {t z a' b' : PowerSeries S}

theorem AtOrder.coordinate (h : AtOrder 1 x) :
    ∃ u : PowerSeries S ≃ₐ[S] PowerSeries S, u X = x := by
  have c := X_dvd_iff.mp (by simpa using h.dvd)
  apply Binary.disc_exists c
  intro f
  apply h.strict
  rw [X_pow_dvd_iff]
  intro i hi
  interval_cases i
  · rwa [coeff_zero_eq_constantCoeff_apply]
  · exact f

theorem rescale (h : IsUnit a) (p : AtOrder 1 x) :
    ∃ u : PowerSeries S ≃ₐ[S] PowerSeries S, a * u X = x := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨u,k⟩ := ((order_zero.mpr v⁻¹.isUnit).mul p).coordinate
  exact ⟨u,by rw [k,Units.mul_inv_cancel_left]⟩

theorem align (h : Pair A B a b) (k : Pair A B x y)
    (p : AtOrder 0 b) (q : AtOrder 1 y) :
    ∃ (σ : PowerSeries S ≃ₐ[S] PowerSeries S) (t : (PowerSeries S)ˣ),
      σ a = t.val * b ∧ σ x = t.val * y := by
  have u := order_zero.mp p
  have w := h.unit u
  obtain ⟨f,hf⟩ := rescale w (q.same (by decide) k.jet)
  obtain ⟨g,hg⟩ := rescale u q
  let σ := f.symm.trans g
  have l : σ (f X) = g X := by simp [σ]
  obtain ⟨r,hr⟩ := u
  obtain ⟨s,hs⟩ := w.map σ
  let t := s * r⁻¹
  have z : σ a = t.val * b := by rw [← hr,← hs];simp [t]
  exact ⟨σ,t,z,by rw [← hf,← hg,map_mul,l,z,mul_assoc]⟩

end
end EPI.Elliptic.MarkedChart
