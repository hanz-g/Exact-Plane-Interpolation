import EPIPaperINodeSimple

/-! A point of the scheme-theoretic overlap of the actual two pieces is precisely a blocked point. Its stalk has length one. -/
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

open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.Splice
variable {f g : Bin K}

attribute [local instance] RingHom.ker_isPrime

def OnJoint (S : Expansion K m) (z : Fin 2 → K) : Prop :=
  ∃ ρ : JointRing S →+* K, ρ.comp (Ideal.Quotient.mk (seamIdeal S)) = eval z

def SimpleJoint (S : Expansion K m) (z : Fin 2 → K) : Prop :=
  ∃ ρ : JointRing S →+* K, ρ.comp (Ideal.Quotient.mk (seamIdeal S)) = eval z ∧
    ∃ E : Localization.AtPrime ρ.ker ≃+* K, ∀ r, E (algebraMap _ _ r) = ρ r

theorem joint_iff (b : regular S z) : OnJoint S z ↔ Blocked S z := by
  rw [blocked_iff b]
  constructor
  · rintro ⟨ρ,h⟩
    have zero (r : Bin K) (p : r ∈ seamIdeal S) : eval z r = 0 := by
      rw [← h,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr p,map_zero]
    exact b.contact (zero _ (Ideal.subset_span (Set.mem_insert _ _)))
      (zero _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  intro h
  obtain ⟨ρ,r,_⟩ := simple_stalk h
  exact ⟨ρ,r⟩

theorem simple_iff (b : regular S z) : SimpleJoint S z ↔ Blocked S z := by
  constructor
  · rintro ⟨ρ,t,_⟩
    exact (joint_iff b).mp ⟨ρ,t⟩
  intro h
  exact simple_stalk ((blocked_iff b).mp h)

def LocalGluing (S : Expansion K m) (z : Fin 2 → K) : Prop :=
  (∃ d : Splice.Data S, Function.Injective d.restrictions ∧
    Function.Exact d.restrictions d.boundary ∧ Function.Surjective d.boundary) ∧
    (OnJoint S z ↔ Blocked S z) ∧ (OnJoint S z → SimpleJoint S z)

theorem glue_at (b : regular S z) (l : Separate S) : LocalGluing S z := by
  obtain ⟨d⟩ := l.data
  exact ⟨⟨d,d.sequence⟩,joint_iff b,fun x => (simple_iff b).mpr ((joint_iff b).mp x)⟩

end
end EPI.Incidence.Coble.SpecialNode
