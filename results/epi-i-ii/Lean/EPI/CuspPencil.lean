import EPI.CuspQuadratic

/-! The one-generator test, the complete limiting system of decics, and the normalized tangent formulation are equivalent for an actual slow member. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

open Module EPIShared.ActualAtSitesMatrix
variable {n k d : ℕ} {ι : Type} [Fintype ι]

variable {x : ι → R K} {y : ι → R L}

open EPI.Leading
variable {j ℓ : R K} {r' : R L}

variable {u : Point K} {t : MarkedPair p (site (point e)) w}

/-- The limiting plane system cuts out exactly the chosen two-dimensional space of quadratics. -/
def NormalPencil (p : Place S K L) (x : Point K) (w : Ten → L × L) :=
  ∀ (j f : R K) (Q : H 2 K), Actual (site x) J j → f ∈ sections (site x) quartic →
    residualRelation x 4 2 1 f Q → Q.IsHomogeneous 2 →
    (Extends p w j f ↔ ∃ a b, Q = quadratic a b)

variable [CharZero K] [IsAlgClosed K]

theorem NormalPencil.one_generator (u : NormalPencil p (point e) w) : DecicMatch p (point e) w := by
  obtain ⟨j,t,_⟩ := marked_equation e
  obtain ⟨f,a⟩ := probe_exists e
  obtain ⟨y,l,m⟩ := (u _ _ _ t a.1 a.2 (quadratic_hom _ _)).mpr ⟨0,1,rfl⟩
  exact ⟨j,f,y,t,a,l,m⟩

theorem Coupled.normal (t : MarkedPair p (site (point e)) w)
    (z : Coupled p (point e) w s ℓ) : NormalPencil p (point e) w :=
  fun _ _ _ h i b a => z.pencil t h i b a

theorem pencil_equivalence (t : MarkedPair p (site (point e)) w)
    (q : Actual w slow s) :
    (NormalPencil p (point e) w ↔ DecicMatch p (point e) w) ∧
    (DecicMatch p (point e) w ↔
      ∃ (c : L) (r : R K), c ≠ 0 ∧ Coupled p (point e) w (c • s) r) := by
  have r : (∃ (c : L) (r : R K), c ≠ 0 ∧ Coupled p (point e) w (c • s) r) →
      NormalPencil p (point e) w := by
    rintro ⟨_,_,_,a⟩
    exact a.normal t
  exact ⟨⟨fun a => a.one_generator,fun a => r (a.tangent t q)⟩,
    ⟨fun a => a.tangent t q,fun a => (r a).one_generator⟩⟩

theorem NormalPencil.dimensions (t : MarkedPair p (site (point e)) w)
    (u : NormalPencil p (point e) w) (q : Actual w slow s) :
    h0 (site (point e)) decic = 3 ∧ h0 w decic = 2 ∧
    h0 (site (point e)) partner = 1 ∧ h0 w partner = 0 := by
  obtain ⟨_,_,_,z⟩ := u.one_generator.tangent t q
  refine ⟨decic_three e,z.decic_dimension t,partner_one e,?_⟩
  exact Nat.eq_zero_of_not_pos (fun y => z.no_partner t (h0_positive.mp y))

theorem NormalPencil.cusp [IsAlgClosed L] (t : MarkedPair p (site (point e)) w)
    (u : NormalPencil p (point e) w)
    (b : Actual w fast g) (q : Actual w slow s) (f : Prime g) (r : Prime s)
    (c : Component w a) (h : projection a = n • ray) : Kdot a ≤ 0 :=
  fast_slow t u.one_generator b q f r c h

end
end EPI.Incidence.Coble.Cusp
