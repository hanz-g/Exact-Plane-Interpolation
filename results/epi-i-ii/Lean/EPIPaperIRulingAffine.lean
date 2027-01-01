import EPIPaperIRulingAxis

/-! The transition on the complement of the old divisor is affine. Evaluate the universal point and its inverse instead of comparing the radial formulas. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.ModifiedChart
open EPI.Incidence.Coble.BridgeProduct
open EPI.Incidence.Coble.ProjectiveRows
open EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.LabelFrame
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees
open Polynomial
universe u
variable {K : Type u} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A B : Type u} [CommRing A] [CommRing B] {x y z : A}
variable {ρ : Plane K →+* A}

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec contract Rees)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.PlaneBase (ofRing)

variable {U Y : Scheme.{u}} {J D : U.IdealSheafData}
variable {p : Y ⟶ U} {q : Y ⟶ SpecOf (Plane K)}
variable {r : Roof J (baseCentre S) p q} {C : Charts S}
variable {w : SpecOf A ⟶ Y} {P : SpecOf A ⟶ J.blowup}

variable {O : J.blowup.IdealSheafData} {b : SpecOf A ⟶ U}

theorem Axis.poly (l n : Axis J O b) :
    ∃ f : Polynomial A, ∀ {R : Type u} [CommRing R] (σ : A →+* R) (x : R),
      l.atValue σ x = n.atValue σ (f.eval₂ σ x) := by
  obtain ⟨f,h⟩ := n.all Polynomial.C (l.atValue Polynomial.C X)
    (l.projects _ _) (l.avoids _ _)
  refine ⟨f,?_⟩
  intro R _ σ x
  let e := Polynomial.eval₂RingHom σ x
  have m : e.comp Polynomial.C = σ := RingHom.ext fun _ => Polynomial.eval₂_C _ _
  have j : e X = x := Polynomial.eval₂_X _ _
  have v := congrArg (fun a => ofRing e ≫ a) h
  change ofRing e ≫ _ = ofRing e ≫ _ at v
  rw [n.natural,l.natural,j,m] at v
  exact v.symm

theorem linear {p q : Polynomial K} (h : p.comp q = X) :
    ∃ a b : K, a ≠ 0 ∧ p = Polynomial.C a * X + Polynomial.C b := by
  have d := congrArg natDegree h
  rw [natDegree_comp,natDegree_X] at d
  have v : p.natDegree = 1 := Nat.eq_one_of_dvd_one ⟨_,d.symm⟩
  have e := Polynomial.eq_X_add_C_of_natDegree_le_one v.le
  refine ⟨p.coeff 1,p.coeff 0,?_,e⟩
  have nz : p ≠ 0 := by
    intro y
    rw [y,natDegree_zero] at v
    exact Nat.zero_ne_one v
  rw [← v]
  exact leadingCoeff_ne_zero.mpr nz

theorem affine {k : SpecOf K ⟶ U} (l n : Axis J O k) :
    ∃ a b : K, a ≠ 0 ∧ ∀ {R : Type u} [CommRing R] (σ : K →+* R) (x : R),
      l.atValue σ x = n.atValue σ (σ a * x + σ b) := by
  obtain ⟨p,h⟩ := l.poly n
  obtain ⟨q,g⟩ := n.poly l
  have w : p.comp q = X := by
    apply n.inj Polynomial.C
    have y := (g Polynomial.C X).trans (h Polynomial.C (q.eval₂ Polynomial.C X))
    change n.atValue Polynomial.C X = n.atValue Polynomial.C (p.comp (q.comp X)) at y
    rw [Polynomial.comp_X] at y
    exact y.symm
  obtain ⟨a,b,r,rfl⟩ := linear w
  refine ⟨a,b,r,?_⟩
  intro R _ σ x
  rw [h σ x,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_C]

end
end EPI.Incidence.Coble.RulingPoint
