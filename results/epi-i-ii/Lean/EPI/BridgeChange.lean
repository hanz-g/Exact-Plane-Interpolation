import EPI.BridgeBinary

/-! Two linear substitutions with scalar composite. The determinant is the square of the first coordinate. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q : A} {F G : Bin A}

def change (s q : A) : Bin A →+* Bin A :=
  plug (C s * X 0) (C s * X 1 + C q * X 0)

theorem pair_change (s q a b : A) (F : Bin A) :
    atPair a b (change s q F) = atPair (s*a) (s*b + q*a) F := by
  simp [change,pair_plug]

theorem change_hom (s q : A) (h : F.IsHomogeneous m) : (change s q F).IsHomogeneous m := by
  simpa only [change,one_mul] using plug_hom h ((isHomogeneous_X A 0).C_mul s)
    (((isHomogeneous_X A 1).C_mul s).add ((isHomogeneous_X A 0).C_mul q))

theorem change_map (φ : A →+* B) (s q : A) (F : Bin A) :
    MvPolynomial.map φ (change s q F) = change (φ s) (φ q) (MvPolynomial.map φ F) := by
  have l : (MvPolynomial.map φ).comp (change s q) =
      (change (φ s) (φ q)).comp (MvPolynomial.map φ) := by
    ext i
    · simp [change,plug]
    · fin_cases i <;> simp [change,plug]
  exact DFunLike.congr_fun l F

theorem pair_ext [IsDomain A] [Infinite A] (k : ∀ a b, atPair a b F = atPair a b G) : F = G := by
  apply MvPolynomial.funext
  intro x
  have p : ![x 0,x 1] = x := by funext i;fin_cases i <;> rfl
  simpa only [atPair,p] using k (x 0) (x 1)

theorem cancel_change [IsDomain A] [Infinite A] (h : F.IsHomogeneous m) (s q : A) :
    change s (-q) (change s q F) = C (s^(2*m)) * F := by
  apply pair_ext
  intro a b
  rw [pair_change,pair_change,show s*(s*a) = s^2*a by ring,
    show s*(s*b+ -q*a)+q*(s*a) = s^2*b by ring,
    pair_scale h,map_mul,pair_const,pow_mul]

end
end EPI.Incidence.Coble.Bridge
