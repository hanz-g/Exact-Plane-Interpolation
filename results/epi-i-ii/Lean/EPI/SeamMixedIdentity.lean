import EPI.SeamMixedThrough

/-! A form of bidegree (3,1) cancels exactly the two omitted conductor factors. -/
namespace EPI.Incidence.Coble.MixedInverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet Image MvPolynomial
open EPI.Incidence.Coble.NormalBase
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable {e : FieldOfDefinition →+* K} {x : Point K} {j : Ten} {n : Node}
variable {p : K × K} {F G : H 3 K} {d : ℕ} {Q : Quartics (point e)}
variable {u v w : Fin 2 → A} {P R : Fin 3 → A} {a b c : A} {i k : Fin 2}

structure Mixed (p : K × K) (F : H 3 K) where
  g : H 3 K
  h : H 3 K
  left : g.IsHomogeneous 3
  right : h.IsHomogeneous 3
  formula : F = originAt p 0 * g + originAt p 1 * h

def chosen (Q : Quartics (point e)) (j : Ten) (i k : Fin 2) :
    Mixed (site (point e) j) (Q.forms i k) :=
  Classical.choice (by
    obtain ⟨g,h,l,r,t⟩ := quartic_split Q j i k
    exact ⟨⟨g,h,l,r,t⟩⟩)

def Mixed.apply (m : Mixed p F) (P : Fin 3 → A) (u : Fin 2 → A) :=
  u 0 * aeval P m.g + u 1 * aeval P m.h

theorem Mixed.scale (m : Mixed p F) (P : Fin 3 → A) (u : Fin 2 → A) (a b : A) :
    m.apply (a • P) (b • u) = a^3*b * m.apply P u := by
  rw [apply,apply,MixedInverse.scale m.left,MixedInverse.scale m.right]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem Mixed.pull (m : Mixed (site (point e) j) F) :
    Image.pull (point e) F = NormalBase.pair (point e) j *
      m.apply (Image.V (point e)) (NormalBase.numerator e j) := by
  calc
    Image.pull (point e) F =
        Image.pull (point e) (originAt (site (point e) j) 0 * m.g +
          originAt (site (point e) j) 1 * m.h) := congrArg _ m.formula
    _ = _ := by
      rw [map_add,map_mul,map_mul,NormalBase.divides e j 0,NormalBase.divides e j 1,
        Mixed.apply,Image.pull]
      ring

theorem cancelled (Q : Quartics (point e)) (j : Ten) (i k : Fin 2) :
    (chosen Q j i k).apply (Image.V (point e)) (NormalBase.numerator e j) =
      remainder (point e) (ordered j) * X i^3 * X k := by
  apply mul_left_cancel₀ (pair_ne (point e) j)
  rw [← Mixed.pull,(Q.inv i).equations,remainder_identity _ (ordered j)]
  change NormalBase.pair (point e) j * _ * _ * _ = _
  ring
end
end EPI.Incidence.Coble.MixedInverse
