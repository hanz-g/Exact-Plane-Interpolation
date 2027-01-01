import EPIPaperINodeBoth

/-! Intrinsic incidence graph: an edge is an actual point of the intersection ring modulo change of chart, and its ends are the corresponding old component and sheet. -/
namespace EPI.Incidence.Coble.SpecialNode
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image Bridge EPI.Leading
variable {K : Type*} [Field K] {m : ℕ} {z : Fin 2 → K} {S : Expansion K m}

open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.FastCurve
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    (V : Cover T s)

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.Overlap
variable [CharZero K] [IsAlgClosed K]

def Inter (e : FieldOfDefinition →+* K) (F : Window K → Expansion K m) :=
  {p : Window K // Allowed e p ∧ OnJoint (F p) p.xy}

def glueInter (e : FieldOfDefinition →+* K) (F : Window K → Expansion K m) :
    Setoid (Inter e F) :=
  Setoid.comap Subtype.val ⟨SamePoint,same_point_equiv⟩

abbrev Intersections (e : FieldOfDefinition →+* K) (F : Window K → Expansion K m) :=
  Quotient (glueInter e F)

def points_equiv {F : Window K → Expansion K m}
    (h : ∀ p, Allowed e p → regular (F p) p.xy) : Inter e F ≃ Singular e F where
  toFun p := ⟨p.val,p.property.1,(joint_iff (h _ p.property.1)).mp p.property.2⟩
  invFun p := ⟨p.val,p.property.1,(joint_iff (h _ p.property.1)).mpr p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def fastJoint : Intersections e (fast V) ≃ Nodes e (fast V) :=
  Quotient.congr (points_equiv (fun p l => (regular_both V p l).2.1)) (fun _ _ => Iff.rfl)

def slowJoint : Intersections e (slow V) ≃ Nodes e (slow V) :=
  Quotient.congr (points_equiv (fun p l => (regular_both V p l).2.2)) (fun _ _ => Iff.rfl)

theorem intersection_count :
    Nat.card (Intersections e (fast V)) = 22 ∧ Nat.card (Intersections e (slow V)) = 2 := by
  rw [Nat.card_congr (fastJoint V),Nat.card_congr (slowJoint V)]
  exact count V

omit [Field K] [CharZero K] [IsAlgClosed K] in
theorem unique_old (p : Window K) (i j : Option (Fin 9)) (b : Old p i) :
    Old p j ↔ i = j := by
  cases p <;> simp only [Old] at b ⊢
  · rw [b,eq_comm]
  · rw [b,eq_comm]

theorem incidence (a : LabelFrame.Atlas V) (p : Inter e (fast V)) (i : Option (Fin 9)) (j : Fin 11) :
    fastJoins V (fastJoint V (Quotient.mk _ p)) (.inl i) (.inr j) ↔
      Old p.val i ∧ OnSheet V p.val j := by
  let q : Singular e (fast V) := points_equiv (fun p l => (regular_both V p l).2.1) p
  change fastJoins V (Quotient.mk _ q) _ _ ↔ Old q.val i ∧ OnSheet V q.val j
  rw [unique_old q.val _ i (fast_ends V q).1,fast_tag V a q]
  simp [fastJoins,joins,eq_comm]

end
end EPI.Incidence.Coble.SpecialNode
