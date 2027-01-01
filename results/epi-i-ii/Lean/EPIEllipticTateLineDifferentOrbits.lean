import EPIEllipticTateLineScalarReversal

/-! The two translates differ by half the period. Their separation follows from the norm and requires no torsion hypothesis on the marked point. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}


omit [CompleteSpace K] [IsUltrametricDist K] in
theorem cl_half (hq : ‖(q : K)‖ < 1) : cl (q^2) q ≠ 1 := by
  intro e
  change (QuotientGroup.mk q : Point (q^2)) = 1 at e
  rw [QuotientGroup.eq_one_iff] at e
  obtain ⟨j,h⟩ := e
  change (q^2)^j = q at h
  rw [← zpow_natCast,← zpow_mul] at h
  have b := congrArg (fun u : Kˣ => ‖(u:K)‖) h
  simp only [Units.val_zpow_eq_zpow_val,norm_zpow] at b
  have f := (zpow_right_strictAnti₀ (norm_pos_iff.mpr q.ne_zero) hq).injective
    (show ‖(q:K)‖^((2:ℤ)*j) = ‖(q:K)‖^(1:ℤ) by rw [zpow_one];exact b)
  omega

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem two_orbits (hq : ‖(q : K)‖ < 1) (p : Kˣ) : cl (q^2) (p/q) ≠ cl (q^2) p := by
  intro h
  have j : cl (q^2) (p/(p/q)) = 1 := by rw [map_div,div_eq_one,h]
  rw [div_div_cancel] at j
  exact cl_half hq j

theorem Represents.equiv {s : Finset (Point q)} (f : Represents hq b d F)
    (g : Represents hq c d G) (e : ∀ z, cl q z ∉ s → F z = G z) : F = G := by
  obtain ⟨hd,f,k⟩ := f
  obtain ⟨_,g,l⟩ := g
  have w := agree hq hd f g s (fun z hz => by rw [k,l,e z hz])
  funext z
  rw [← k,← l]
  refine (series hq hd f z).unique ((series hq hd g z).congr_fun ?_)
  intro i
  rw [w]

end
end EPI.Elliptic.TateLine
