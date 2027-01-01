import BiranIIStalkPlace

/-! A system of rational frames and the local rings on each chart. -/
namespace BiranII
noncomputable section
variable {K L ρ : Type*} [Field K] [Field L] [Algebra K L]
    (R : ρ → CoefficientChart K L) (S : ρ → Set (Submodule K L))

def framesCompatible : Prop :=
  ∀ (i j : ρ) (M : Submodule K L), M ∈ S i → M ∈ S j →
    (R j).frame / (R i).frame ∈ M

def chartStalks (K A L : Type*) [Field K] [CommRing A] [Algebra K A] [Field L] [Algebra K L]
    [Algebra A L] [IsScalarTower K A L] : Set (Submodule K L) :=
  Set.range fun p : A →ₐ[K] K => stalkSpace p L

def validPlaces : Prop :=
  ∀ (i : ρ) (M : Submodule K L), M ∈ S i →
    (R i).regular ≤ M ∧ ∀ a b, a ∈ M → b ∈ M → a*b ∈ M

theorem frame_transfers (ht : framesCompatible R S) (hv : validPlaces R S)
    (i j : ρ) (M : Submodule K L) (hi : M ∈ S i) (hj : M ∈ S j)
    (z : L) (hz : z * (R i).frame ∈ M) : z * (R j).frame ∈ M := by
  have h := (hv i M hi).2 _ _ hz (ht i j M hi hj)
  rwa [mul_assoc,mul_div_cancel₀ _ (R i).unit] at h

def localSection (i : ρ) : Submodule K L :=
  (R i).regular.comap (LinearMap.mulRight K (R i).frame)

def pairSection (i j : ρ) : Submodule K L :=
  ⨅ M ∈ S i ∩ S j, Submodule.comap (LinearMap.mulRight K (R i).frame) M

theorem mem_pair (i j : ρ) (z : L) : z ∈ pairSection R S i j ↔
    ∀ M ∈ S i ∩ S j, z * (R i).frame ∈ M := by
  simp only [pairSection,Submodule.mem_iInf]
  rfl

theorem pair_left (h : validPlaces R S) (i j : ρ) :
    localSection R i ≤ pairSection R S i j :=
  fun z hz => (mem_pair R S i j z).mpr fun M hm => (h i M hm.1).1 hz

theorem pair_right (h : validPlaces R S) (e : framesCompatible R S) (i j : ρ) :
    localSection R j ≤ pairSection R S i j :=
  fun z hz => (mem_pair R S i j z).mpr fun M hm =>
    frame_transfers R S e h j i M hm.2 hm.1 z ((h j M hm.2).1 hz)

end
end BiranII
