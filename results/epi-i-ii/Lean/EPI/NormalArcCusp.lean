import EPI.NormalArcSpecialize

/-! Part I, Lemma 4.2 along the chosen first-order normal direction. The generic slow member need only be effective. No hypothesis on a decic lift over the base or on the limiting tangent remains. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

variable {d m n : ℕ} {P : K × K} {Q : L × L} {U : Vec K}

variable {A : Arc p} {x dx y dy : K} {b c : L}

variable {u : Motion K} {df dr : R K}
open EPI.Leading

variable [CharZero K] [IsAlgClosed K] {j : R K}

theorem coupled_of_balanced (t : ArcMotion A (site (point e)) w u) (h : Actual (site (point e)) J j)
    (a : ∀ r, slowCorrection (site (point e)) j r u →
      Balanced (point e) (gradient (site (point e)) (derivative j r u)))
    (b : s ∈ sections w slow) (z : s ≠ 0) :
    ∃ (c : L) (ℓ : R K), c ≠ 0 ∧ Coupled p (point e) w (c • s) ℓ := by
  obtain ⟨d,k,q⟩ := lift_one t.marks (slow_one e) (slow_mem h) h.nz b z
  obtain ⟨r,m⟩ := developed A q
  have l := (sections w slow).smul_mem d b
  obtain ⟨i,g⟩ := mem_sections.mp l
  have y : slowCorrection (site (point e)) j r u := by
    refine ⟨?_,fun i => m.orders t i (g i)⟩
    rw [mem_restrictTotalDegree]
    exact m.expand.degree.trans i
  have v := (m _ _ _ (t 0)).initial (double_linear h)
  rw [← map_smul,smul_smul] at v
  exact ⟨_,_,mul_ne_zero (inv_ne_zero A.nonzero) k,
    (sections w slow).smul_mem _ b,v,a r y⟩

theorem Test.coupled (t : ArcMotion A (site (point e)) w u) (h : Actual (site (point e)) J j)
    (a : Test (point e) j u) (b : s ∈ sections w slow) (z : s ≠ 0) :
    ∃ (c : L) (ℓ : R K), c ≠ 0 ∧ Coupled p (point e) w (c • s) ℓ :=
  coupled_of_balanced t h (fun _ c => a.balance h.mem c) b z

theorem Test.systems (t : ArcMotion A (site (point e)) w u) (h : Actual (site (point e)) J j)
    (a : Test (point e) j u) (b : Effective w slow) :
    NormalPencil p (point e) w ∧ h0 w decic = 2 ∧ ¬Effective w partner := by
  obtain ⟨_,s,y,r⟩ := b
  obtain ⟨_,_,_,v⟩ := a.coupled t h y r
  exact ⟨v.normal t.marks,v.decic_dimension t.marks,v.no_partner t.marks⟩

theorem Test.cusp [IsAlgClosed L] (t : ArcMotion A (site (point e)) w u)
    (h : Actual (site (point e)) J j) (r : Test (point e) j u)
    (b : Actual w fast g) (q : Actual w slow s) (b' : Prime g) (q' : Prime s)
    (c : Component w a) (l : projection a = n • ray) : Kdot a ≤ 0 :=
  (r.systems t h q.effective).1.cusp t.marks b q b' q' c l

theorem test_systems {F : H 3 K} (e : FieldOfDefinition →+* K) (z : Equation (point e) F) :
    ∃ u, ¬sexticLift (site (point e)) (affine F) u ∧
      ∀ {w : Ten → L × L}, ArcMotion A (site (point e)) w u → Effective w slow →
      NormalPencil p (point e) w ∧ h0 w decic = 2 ∧ ¬Effective w partner := by
  obtain ⟨u,l⟩ := test_exists e z
  exact ⟨u,l.transverse,fun {_} t b => l.systems t (affine_sextic e z).1 b⟩

end
end EPI.Incidence.Coble.Normal
