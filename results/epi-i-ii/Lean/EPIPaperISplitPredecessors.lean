import EPIPaperIIntrinsicProfiles

/-! Intrinsic crossing profiles. At the predecessor the symbols
on the two branches can be lifted independently. The argument
uses the strict cuts, without passing to a completed ring. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t g : A} {p q w u m r : ℕ} {ρ : A →+* B}
variable {a b h j k : ℕ}

variable [IsDomain A] [IsDomain B] [DecompositionMonoid B] (C : Crossing A B)

def Crossing.pairIdeal (q p w u : ℕ) := C.weight q w ⊓ C.rev.weight p u

theorem Crossing.profile_eq (hq : 0 < q) (hp : 0 < p) (hw : w ≤ q*a) :
    C.profile q p a b w =
      C.weight q (w+1) ⊔ C.pairIdeal q p w (p*b-(q*a-w)) := by
  unfold Crossing.profile
  rw [allowed_eq _ _ _ hq hp hw,C.par.joint_eq C.hx C.hy C.cop hq hp]
  rfl

theorem Crossing.frames (C' : Crossing A B) {z g : A} (u v : Aˣ)
    (hq : 0 < q) (hp : 0 < p) (hw : w ≤ q*a)
    (e : C'.t = C.t) (fx : C'.x = u.val*C.x+C.t^q*z)
    (fy : C'.y = v.val*C.y+C.t^p*g) :
    C'.profile q p a b w = C.profile q p a b w := by
  rw [C'.profile_eq hq hp hw,C.profile_eq hq hp hw]
  unfold Crossing.pairIdeal Crossing.weight
  change initialWeightIdeal C'.x C'.t q (w+1) ⊔
    (initialWeightIdeal C'.x C'.t q w ⊓ initialWeightIdeal C'.y C'.t p _) = _
  rw [e,initialWeightIdeal_eq_of_unit_coordinate_change u q _ fx,
    initialWeightIdeal_eq_of_unit_coordinate_change u q _ fx,
    initialWeightIdeal_eq_of_unit_coordinate_change v p _ fy]
  rfl

theorem Crossing.partial_lift (hq : 0 < q) (hp : 0 < p) (ha : 0 < a)
    (nt : NoTie q p a b) (f : g ∈ C.profile q p a b (q*a-1)) :
    ∃ z, z ∈ C.pairIdeal q p (q*a-1) (p*b) ∧ g-z ∈ C.weight q (q*a) := by
  unfold Crossing.profile at f
  rw [predecessor_eq _ _ _ hq hp ha nt, C.par.joint_eq C.hx C.hy C.cop hq hp] at f
  obtain ⟨r,hr,z,hz,rfl⟩ := Submodule.mem_sup.mp f
  exact ⟨z,hz,by rwa [add_sub_cancel_right]⟩

theorem Crossing.split_previous (hq : 0 < q) (hp : 0 < p)
    (ha : 0 < a) (hb : 0 < b) (nt : NoTie q p a b)
    (f : x ∈ C.profile q p a b (q*a-1)) (s : y ∈ C.rev.profile p q b a (p*b-1)) :
    ∃ z, z ∈ C.pairIdeal q p (q*a-1) (p*b-1) ∧
      x-z ∈ C.weight q (q*a) ∧ y-z ∈ C.rev.weight p (p*b) := by
  obtain ⟨r,⟨r₁,r₂⟩,r₃⟩ := C.partial_lift hq hp ha nt f
  obtain ⟨v,⟨v₁,v₂⟩,v₃⟩ := C.rev.partial_lift hp hq hb nt.symm s
  refine ⟨r+v,⟨?_,?_⟩,?_,?_⟩
  · exact Ideal.add_mem _ r₁ (monotone_weight _ _ _ (Nat.sub_le _ _) v₂)
  · exact Ideal.add_mem _ (monotone_weight _ _ _ (Nat.sub_le _ _) r₂) v₁
  · rw [← sub_sub]
    exact Ideal.sub_mem _ r₃ v₂
  · rw [add_comm r,← sub_sub]
    exact Ideal.sub_mem _ v₃ r₂

end
end EPI.Incidence.Coble.TwoWeights
