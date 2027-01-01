import EPIEllipticTateLineDivision

/-! Use scalar theta sections through their values. Equality away from finitely many orbits entails literal equality of functions. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K]


def Represents (hq : ‖(q : K)‖ < 1) (c : Kˣ) (d : ℕ) (F : Kˣ → K) : Prop :=
  ∃ (hd : 0 < d) (f : Space q c d), ∀ u, value hq hd u f = F u

variable {hq}
variable {F G : Kˣ → K}

omit [IsUltrametricDist K] in
theorem Represents.shift (f : Represents hq c d F) (u : Kˣ) :
    F (q*u) = ↑(c⁻¹ * u^(-(d:ℤ))) * F u := by
  obtain ⟨p,f,k⟩ := f
  rw [← k,← k,recurrence]

theorem Represents.ext (f : Represents hq c d F) (g : Represents hq c d G)
    (s : Finset (Point q)) (k : ∀ u, cl q u ∉ s → F u = G u) : F = G := by
  obtain ⟨p,f,a⟩ := f
  obtain ⟨_,g,b⟩ := g
  have v : f = g := unique hq p s (fun x l => by rw [a,b,k x l])
  subst g
  exact funext fun u => (a u).symm.trans (b u)

omit [IsUltrametricDist K] in
theorem Represents.smul (f : Represents hq c d F) (r : K) :
    Represents hq c d (fun u => r * F u) := by
  obtain ⟨p,f,a⟩ := f
  exact ⟨p,r • f,fun x => by rw [map_smul,a,smul_eq_mul]⟩

omit [IsUltrametricDist K] in
theorem Represents.sub (f : Represents hq c d F) (g : Represents hq c d G) :
    Represents hq c d (fun u => F u - G u) := by
  obtain ⟨p,f,a⟩ := f
  obtain ⟨_,g,b⟩ := g
  exact ⟨p,f-g,fun x => by rw [map_sub,a,b]⟩

theorem Represents.mul (f : Represents hq b d F) (g : Represents hq c e G) :
    Represents hq (b*c) (d+e) (fun u => F u * G u) := by
  obtain ⟨p,f,a⟩ := f
  obtain ⟨r,g,j⟩ := g
  exact ⟨by omega,product f g,fun x => (value_product hq p r f g x).trans (by rw [a,j])⟩

end
end EPI.Elliptic.TateLine
