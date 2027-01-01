import EPI.AdjointMoments

/-! The global lower estimate for the length of a dual obstruction. This
uses the minimal annihilator, not an arbitrary curve containing its support. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable (φ : R K →ₗ[K] K)

theorem area {s t : ℕ} (i : 1 ≤ s) (h : s ≤ t) :
    tri (s-1) + tri t = tri (t-s) + s*t := by
  have a := tri_double (s-1)
  have b := tri_double t
  have c := tri_double (t-s)
  rw [show s-1+1 = s by omega] at a
  nlinarith [congrArg (fun x : ℕ => x*s) (show s-1+1 = s by omega),
    congrArg (fun x : ℕ => x*(x+1)) (show (t-s)+s = t by omega)]

theorem lower [Infinite K] [Module.Finite K (AlgebraOf φ)] (nv : φ ≠ 0)
    (w : ZeroBelow φ (d+1)) (h : Minimal φ f) (e : 2*f.totalDegree ≤ d+3) :
    f.totalDegree * (d+3-f.totalDegree) ≤ colength (radical φ) := by
  have r := positive φ nv h.1 h.2.1
  have u := complementary φ w (k:=f.totalDegree-1) (m:=d+3-f.totalDegree) (by omega)
  rw [minimal_full φ h (Nat.sub_le ..)] at u
  have x := minimal_piece φ h w (k:=d+3-f.totalDegree) (by omega)
  have i := area r (t:=d+3-f.totalDegree) (by omega)
  omega

theorem bounds [Infinite K] [Module.Finite K (AlgebraOf φ)] (nv : φ ≠ 0)
    (w : ZeroBelow φ (d+1)) (h : Minimal φ f) (a : 4*colength (radical φ) < (d+3)^2) :
    1 ≤ f.totalDegree ∧ 2*f.totalDegree ≤ d+3 ∧
      f.totalDegree*(d+3-f.totalDegree) ≤ colength (radical φ) := by
  have e : 2*f.totalDegree ≤ d+3 := le_of_not_gt fun t => a.not_ge (middle φ w h t)
  exact ⟨positive φ nv h.1 h.2.1,e,lower φ nv w h e⟩

end
end EPI.Adjoint
