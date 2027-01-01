import EPIActualRegularPrincipalPullbackAffine

/-! Algebra on an actual affine trivializing open of the old surface.
The same fraction F/C² is the unique local ideal generator wherever
the residual of C is a unit. This supplies equality of the **ideal
generators** on a common overlap, not the assertion that F/C² is an
ambient unit. -/
namespace EPI.CobleCubicSquareRegularFrame
universe u

theorem cubic_square_unique_residual_generator
    {S : Type u} [CommRing S] (F c e h g : S)
    (hc : c = e*h) (hF : F = e^2*g) (he : IsRegular e) (hh : IsUnit h) :
    ∃! w : S, c^2*w = F ∧ Ideal.span (Set.singleton w) = Ideal.span (Set.singleton g) := by
  let u : Sˣ := hh.unit^2
  let w : S := g * (↑(u⁻¹) : S)
  have hu : (↑u : S) = h^2 := by
    change (↑(hh.unit^2) : S) = h^2
    exact (Units.val_pow_eq_pow_val hh.unit 2).trans (congrArg (fun x : S => x^2) hh.unit_spec)
  have hw : h^2*w = g := by
    rw [← hu]
    change (↑u : S)*(g*↑(u⁻¹)) = g
    calc
      _ = g*((↑u : S)*↑(u⁻¹)) := by ac_rfl
      _ = _ := by rw [Units.mul_inv,mul_one]
  have hws : c^2*w = F := by rw [hc,hF,mul_pow,mul_assoc,hw]
  have hspan : Ideal.span (Set.singleton w) = Ideal.span (Set.singleton g) := by
    apply le_antisymm
    · exact Ideal.span_singleton_le_span_singleton.mpr ⟨(↑(u⁻¹) : S),rfl⟩
    · exact Ideal.span_singleton_le_span_singleton.mpr ⟨h^2,hw.symm.trans (mul_comm _ _)⟩
  have hcReg : IsRegular c := hc.symm ▸ he.mul hh.isRegular
  exact ⟨w,⟨hws,hspan⟩,fun v hv => (hcReg.pow 2).left (hv.1.trans hws.symm)⟩

theorem cubic_square_same_fraction_unique_on_overlap
    {S : Type u} [CommRing S] (c F x y : S) (hc : IsRegular c)
    (hx : c^2*x = F) (hy : c^2*y = F) : x = y :=
  (hc.pow 2).left (hx.trans hy.symm)

end EPI.CobleCubicSquareRegularFrame
