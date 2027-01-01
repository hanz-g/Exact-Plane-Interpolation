import BiranIIDifferenceJet

/-! All-degree affine sections as a single vector space with a
canonical surjective restriction map to any finite fat scheme. -/
namespace BiranII
open LinearMap
noncomputable section
variable {K ι : Type*} [Field K]

def affineFunctions (K : Type*) [Field K] : Submodule K (K × K → K) where
  carrier := {f | finitePlane f}
  add_mem' := finite_plane_add
  zero_mem' := finite_plane_zero
  smul_mem' := by
    rintro a f ⟨d,c,rfl⟩
    exact ⟨_,a • c,(polynomialValues K d).map_smul a c⟩

def polynomialLift {d : ℕ} (c : Lower K d) : affineFunctions K :=
  ⟨planeValue c,d,c,rfl⟩

variable [Infinite K] (n : ι → ℕ) (q : ι → K × K)

def fullJets (f : affineFunctions K) : Targets K n :=
  let h : finitePlane f.val := f.property
  atSites n q h.choose h.choose_spec.choose

theorem full_jets_of {d : ℕ} (c : Lower K d) (f : affineFunctions K)
    (h : planeValue c = f.val) : fullJets n q f = atSites n q d c := by
  let g : finitePlane f.val := f.property
  exact same_polynomial_jet n q _ c (g.choose_spec.choose_spec.trans h.symm)

def affineJets : affineFunctions K →ₗ[K] Targets K n where
  toFun := fullJets n q
  map_add' := by
    rintro ⟨f,d,c,rfl⟩ ⟨g,e,b,rfl⟩
    obtain ⟨s,hs⟩ := upgrade_value (le_max_left d e) c
    obtain ⟨t,ht⟩ := upgrade_value (le_max_right d e) b
    change fullJets n q (polynomialLift c + polynomialLift b) =
      fullJets n q (polynomialLift c) + fullJets n q (polynomialLift b)
    have ha : planeValue (s+t) = (polynomialLift c + polynomialLift b).val := by
      rw [value_add,hs,ht]
      rfl
    rw [full_jets_of n q (s+t) _ ha,full_jets_of n q s (polynomialLift c) hs,
      full_jets_of n q t (polynomialLift b) ht,map_add]
  map_smul' := by
    rintro a ⟨f,d,c,rfl⟩
    have ha : planeValue (a • c) = (a • polynomialLift c).val :=
      (polynomialValues K d).map_smul a c
    change fullJets n q (a • polynomialLift c) = a • fullJets n q (polynomialLift c)
    rw [full_jets_of n q (a • c) _ ha,full_jets_of n q c (polynomialLift c) rfl,map_smul]

theorem affine_jets_of {d : ℕ} (c : Lower K d) :
    affineJets n q (polynomialLift c) = atSites n q d c :=
  full_jets_of n q c _ rfl

theorem affine_jets_onto [Fintype ι] (hq : Function.Injective q) :
    Function.Surjective (affineJets n q) := by
  obtain ⟨d,h⟩ := exhaust_inner n q hq
  rw [previous_sites] at h
  intro z
  obtain ⟨c,rfl⟩ := range_eq_top.mp h z
  exact ⟨_,affine_jets_of n q c⟩

end
end BiranII
