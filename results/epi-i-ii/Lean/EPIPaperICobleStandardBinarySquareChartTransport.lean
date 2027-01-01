import EPISharedSpecMap
import EPIPaperICobleStandardBinaryPolynomialLaurentArrows
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! The two full coordinate-chart formulas for a quadratic map from
the actual binary Proj determine each other. Source coordinate y is
X₀/X₁, target coordinate z is X₁/X₀, so the chart labels swap.
Use the literal Laurent overlap arrows and scheme dominance. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory LaurentPolynomial
open scoped AlgebraicGeometry Polynomial LaurentPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev M {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)
def standardBinarySquarePolynomial : K[X] →+* K[X] :=
  Polynomial.eval₂RingHom Polynomial.C ((Polynomial.X : K[X])^2)

private abbrev p : K[X] →+* LaurentPolynomial K := Polynomial.toLaurent
private abbrev r : K[X] →+* LaurentPolynomial K := standardBinaryLaurentPolynomialReverse K
private abbrev u : (LaurentPolynomial K)ˣ :=
  (LaurentPolynomial.isUnit_T (R := K) (2 : ℤ)).unit
private abbrev l : LaurentPolynomial K →+* LaurentPolynomial K :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C (u K)

private theorem u_eq : ((u K : (LaurentPolynomial K)ˣ) : LaurentPolynomial K)=LaurentPolynomial.T 2 :=
  (LaurentPolynomial.isUnit_T (R := K) (2 : ℤ)).unit_spec

private theorem u_inv_eq : (((u K)⁻¹ : (LaurentPolynomial K)ˣ) : LaurentPolynomial K)=LaurentPolynomial.T (-2) := by
  have h₁ : (LaurentPolynomial.T (2 : ℤ) : LaurentPolynomial K) * ↑((u K)⁻¹) = 1 :=
    (congrArg (fun z => z * (↑((u K)⁻¹) : LaurentPolynomial K)) (u_eq K).symm).trans
      (Units.mul_inv (u K))
  have h₂ : (LaurentPolynomial.T (2 : ℤ) : LaurentPolynomial K)*LaurentPolynomial.T (-2)=1 :=
    (LaurentPolynomial.T_add 2 (-2)).symm.trans (by rw [show (2 : ℤ)+(-2)=0 by decide,LaurentPolynomial.T_zero])
  exact (LaurentPolynomial.isUnit_T (R := K) (2 : ℤ)).mul_left_cancel (h₁.trans h₂.symm)

private theorem square_laurent_forward :
    (p K).comp (standardBinarySquarePolynomial K)=(l K).comp (p K) := by
  apply Polynomial.ringHom_ext
  · intro c
    change p K (standardBinarySquarePolynomial K (Polynomial.C c))=l K (p K (Polynomial.C c))
    exact (congrArg (p K) (Polynomial.eval₂_C _ _)).trans
      ((Polynomial.toLaurent_C _).trans
        ((congrArg (l K) (Polynomial.toLaurent_C c)).trans (LaurentPolynomial.eval₂_C _ _ _)).symm)
  · change p K (standardBinarySquarePolynomial K Polynomial.X)=l K (p K Polynomial.X)
    exact (congrArg (p K) (Polynomial.eval₂_X _ _)).trans
      ((Polynomial.toLaurent_X_pow 2).trans
        ((congrArg (l K) Polynomial.toLaurent_X).trans
          ((LaurentPolynomial.eval₂_T_n LaurentPolynomial.C (u K) 1).trans
            ((pow_one (↑(u K) : LaurentPolynomial K)).trans (u_eq K)))).symm)

private theorem square_laurent_reverse :
    (r K).comp (standardBinarySquarePolynomial K)=(l K).comp (r K) := by
  have hc (c : K) : r K (Polynomial.C c)=LaurentPolynomial.C c :=
    (congrArg (LaurentPolynomial.invert (R := K)) (Polynomial.toLaurent_C c)).trans
      (LaurentPolynomial.invert_C c)
  have hx : r K Polynomial.X=LaurentPolynomial.T (-1) :=
    (congrArg (LaurentPolynomial.invert (R := K)) Polynomial.toLaurent_X).trans
      (LaurentPolynomial.invert_T 1)
  apply Polynomial.ringHom_ext
  · intro c
    change r K (standardBinarySquarePolynomial K (Polynomial.C c))=l K (r K (Polynomial.C c))
    exact (congrArg (r K) (Polynomial.eval₂_C _ _)).trans ((hc c).trans
      ((congrArg (l K) (hc c)).trans (LaurentPolynomial.eval₂_C _ _ _)).symm)
  · change r K (standardBinarySquarePolynomial K Polynomial.X)=l K (r K Polynomial.X)
    have hL : r K (standardBinarySquarePolynomial K Polynomial.X)=LaurentPolynomial.T (-2) := by
      calc
        _ = r K ((Polynomial.X : K[X])^2) := congrArg (r K) (Polynomial.eval₂_X _ _)
        _ = (r K Polynomial.X)^2 := map_pow (r K) _ 2
        _ = (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial K)^2 := congrArg (·^2) hx
        _ = LaurentPolynomial.T (-2) := (LaurentPolynomial.T_pow (-1 : ℤ) 2).trans (by rfl)
    have hR : l K (r K Polynomial.X)=LaurentPolynomial.T (-2) := by
      calc
        _ = l K (LaurentPolynomial.T (-1)) := congrArg (l K) hx
        _ = (↑((u K)⁻¹) : LaurentPolynomial K)^1 :=
          LaurentPolynomial.eval₂_T_neg_n LaurentPolynomial.C (u K) 1
        _ = LaurentPolynomial.T (-2) := (pow_one _).trans (u_inv_eq K)
    exact hL.trans hR.symm

private theorem reverse_Laurent_dominant : IsDominant (M (r K)) := by
  apply (isDominant_iff (M (r K))).mpr
  change Dense (Set.range (PrimeSpectrum.comap (r K)))
  have hi : Function.Injective (r K) :=
    (LaurentPolynomial.invert (R := K)).injective.comp Polynomial.toLaurent_injective
  have h : (r K).ker=⊥ := by
    apply le_antisymm
    · intro x hx
      exact Ideal.mem_bot.mpr (hi ((RingHom.mem_ker.mp hx).trans (map_zero (r K)).symm))
    · exact bot_le
  exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (r K)).mpr
    ((congrArg (fun J : Ideal (K[X]) => J ≤ nilradical (K[X])) h).mpr bot_le)

theorem standardBinarySquare_on_X_of_Z
    (F : standardBinaryProj K ⟶ standardBinaryProj K)
    (hZ : standardBinaryPolynomialChartArrow K 1≫F=
      M (standardBinarySquarePolynomial K)≫standardBinaryPolynomialChartArrow K 0) :
    standardBinaryPolynomialChartArrow K 0≫F=
      M (standardBinarySquarePolynomial K)≫standardBinaryPolynomialChartArrow K 1 := by
  let _ : IsDominant (M (r K)) := reverse_Laurent_dominant K
  let φ := standardBinarySquarePolynomial K
  let c₀ := standardBinaryPolynomialChartArrow K 0
  let c₁ := standardBinaryPolynomialChartArrow K 1
  apply ext_of_isDominant (M (r K))
  change M (r K)≫c₀≫F=M (r K)≫M φ≫c₁
  calc
    _ = (M (r K)≫c₀)≫F := (Category.assoc _ _ _).symm
    _ = (M (p K)≫c₁)≫F := congrArg (·≫F) (standardBinaryPolynomialLaurentChart10 K).symm
    _ = M (p K)≫c₁≫F := Category.assoc _ _ _
    _ = M (p K)≫M φ≫c₀ := congrArg (M (p K)≫·) hZ
    _ = M ((p K).comp φ)≫c₀ := (Category.assoc _ _ _).symm.trans
      (congrArg (·≫c₀) (EPI.Shared.specMap_comp φ (p K)))
    _ = M ((l K).comp (p K))≫c₀ := congrArg (fun f => M f≫c₀) (square_laurent_forward K)
    _ = M (l K)≫M (p K)≫c₀ := (congrArg (·≫c₀) (EPI.Shared.specMap_comp (p K) (l K)).symm).trans
      (Category.assoc _ _ _)
    _ = M (l K)≫M (r K)≫c₁ := congrArg (M (l K)≫·) (standardBinaryPolynomialLaurentChart01 K)
    _ = M ((l K).comp (r K))≫c₁ := (Category.assoc _ _ _).symm.trans
      (congrArg (·≫c₁) (EPI.Shared.specMap_comp (r K) (l K)))
    _ = M ((r K).comp φ)≫c₁ := congrArg (fun f => M f≫c₁) (square_laurent_reverse K).symm
    _ = _ := (congrArg (·≫c₁) (EPI.Shared.specMap_comp φ (r K)).symm).trans (Category.assoc _ _ _)

end EPIPaperI.CobleSecondBlowupChart
