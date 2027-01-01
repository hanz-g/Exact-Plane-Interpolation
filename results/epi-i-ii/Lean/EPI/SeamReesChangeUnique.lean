import EPI.SeamReesChangeKernel

/-! Independence of the integral homogeneous expansion after arbitrary base change, including maps to rings with nilpotents. -/
namespace EPI.Incidence.Coble.ReesChange
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

def On (j h : A) (σ : A →+* B) (x y : B) := σ h * x = σ j * y

theorem pull_zero (r : relation j h ∣ P) (t : On j h σ x y) :
    atPair x y (MvPolynomial.map σ P) = 0 := by
  obtain ⟨Q,rfl⟩ := r
  simp only [relation,map_sub,map_mul,map_C,map_X,pair_const,pair_left,pair_right,
    show σ h * x = σ j * y from t,sub_self,zero_mul]

theorem Sequence.unique (l : Sequence j h) (p : P.IsHomogeneous m) (q : Q.IsHomogeneous m)
    (e : atPair j h P = atPair j h Q) (t : On j h σ x y) :
    atPair x y (MvPolynomial.map σ P) = atPair x y (MvPolynomial.map σ Q) := by
  have u := pull_zero (l.kernel (p.sub q) (by rw [map_sub,e,sub_self])) t
  rwa [map_sub,map_sub,sub_eq_zero] at u

theorem Sequence.multiple (l : Sequence j h) (p : P.IsHomogeneous m) (q : Q.IsHomogeneous m)
    (e : atPair j h P = d * atPair j h Q) (t : On j h σ x y) :
    atPair x y (MvPolynomial.map σ P) = σ d * atPair x y (MvPolynomial.map σ Q) := by
  have u := l.unique p (q.C_mul d) (by rw [map_mul,pair_const,e]) t
  rwa [map_mul,map_C,map_mul,pair_const] at u

end
end EPI.Incidence.Coble.ReesChange
