import BiranIISites
import EPILinearEquivCokernelOfSquare

/-! Reindex the literal original ordered jet target on the full roster
Finset.univ, without changing any label, weight, source, or jet map.
The exact target linear isomorphism induces the actual cokernel iso. -/
namespace BiranII.FullRosterJetCokernel
set_option autoImplicit false
noncomputable section
universe u v

def fullRosterJetTargetsEquiv (k : Type u) [Field k] {ι : Type v} [Fintype ι]
    (n : ι → ℕ) :
    BiranII.Targets k (fun a : (Finset.univ : Finset ι) => n a.val) ≃ₗ[k]
      BiranII.Targets k n := by
  classical
  exact {
    toFun := fun x i => x ⟨i, Finset.mem_univ i⟩
    invFun := fun x a => x a.val
    left_inv := by
      intro x
      funext a
      cases a
      rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem actual_full_roster_jet_target_square
    (k : Type u) [Field k] {ι : Type v} [Fintype ι]
    (n : ι → ℕ) (p : ι → k × k) (d : ℕ) (F : BiranII.Lower k d) :
    fullRosterJetTargetsEquiv k n
      (BiranII.atSites
        (fun a : (Finset.univ : Finset ι) => n a.val)
        (fun a : (Finset.univ : Finset ι) => p a.val) d F) =
      BiranII.atSites n p d F := by
  funext i
  rfl

theorem actual_full_roster_jet_cokernel
    (k : Type u) [Field k] {ι : Type v} [Fintype ι]
    (n : ι → ℕ) (p : ι → k × k) (d : ℕ) :
    Nonempty ((BiranII.Targets k (fun a : (Finset.univ : Finset ι) => n a.val) ⧸
      LinearMap.range (BiranII.atSites
        (fun a : (Finset.univ : Finset ι) => n a.val)
        (fun a : (Finset.univ : Finset ι) => p a.val) d)) ≃ₗ[k]
      (BiranII.Targets k n ⧸ LinearMap.range (BiranII.atSites n p d))) := by
  let f := BiranII.atSites (fun a : (Finset.univ : Finset ι) => n a.val)
    (fun a : (Finset.univ : Finset ι) => p a.val) d
  let g := BiranII.atSites n p d
  let e := fullRosterJetTargetsEquiv k n
  have hSq (x : BiranII.Lower k d) : e (f x) = g x :=
    actual_full_roster_jet_target_square k n p d x
  have hRange : (LinearMap.range f).map e.toLinearMap = LinearMap.range g := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,(hSq x).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨f x,⟨x,rfl⟩,hSq x⟩
  exact ⟨Submodule.Quotient.equiv (LinearMap.range f) (LinearMap.range g) e hRange⟩

end
end BiranII.FullRosterJetCokernel
