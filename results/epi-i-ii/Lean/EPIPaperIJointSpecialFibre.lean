import EPIPaperIMatchingSymbols

/-! The exact special fibre J/tJ in Paper I, §3. We state
surjectivity and injectivity on representatives to work equally
well on an affine chart and at a stalk. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t g : A} {p q w u m r : ℕ} {ρ : A →+* B}
variable {a b h j k : ℕ}

variable [IsDomain A] [IsDomain B] [DecompositionMonoid B] (C : Crossing A B)

omit [IsDomain A] [IsDomain B] [DecompositionMonoid B] in
theorem Crossing.shift_kernel (hq : 0 < q)
    (h : g ∈ C.weight q (q*a+1)) : (C.ρ C.x)^(a+1) ∣ C.ρ g := by
  have u := C.par.special_dvd hq h
  rwa [ceil_successor hq] at u

theorem Crossing.triple_iff (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (nt : NoTie q p a b) (r : B) (x y : A) :
    (∃ g, g ∈ C.pairIdeal q p (q*a) (p*b) ∧
      C.ρ g = (C.ρ C.x)^a*(C.ρ C.y)^b*r ∧
      x-g ∈ C.weight q (q*a+1) ∧ y-g ∈ C.rev.weight p (p*b+1)) ↔
      x ∈ C.profile q p a b (q*a) ∧ y ∈ C.rev.profile p q b a (p*b) ∧
      (C.ρ C.x)^(a+1) ∣ C.ρ x - (C.ρ C.x)^a*(C.ρ C.y)^b*r ∧
      (C.ρ C.y)^(b+1) ∣ C.ρ y - (C.ρ C.x)^a*(C.ρ C.y)^b*r := by
  constructor
  · rintro ⟨g,⟨u,v⟩,e,h,k⟩
    obtain ⟨f,s,_⟩ := C.top hq hp ha hb u v
    rw [← e,← map_sub,← map_sub]
    refine ⟨?_,?_,C.shift_kernel hq h,C.rev.shift_kernel hp k⟩
    · exact (sub_add_cancel x g) ▸ (Ideal.add_mem _ (Submodule.mem_sup_left h) f)
    · exact (sub_add_cancel y g) ▸ (Ideal.add_mem _ (Submodule.mem_sup_left k) s)
  · rintro ⟨f,s,u,v⟩
    exact C.matching hq hp ha hb nt r f s u v

omit [DecompositionMonoid B] in
theorem Crossing.same_triple (hq : 0 < q) (hp : 0 < p) (x y : A) :
    (C.ρ x = C.ρ y ∧ x-y ∈ C.weight q (w+1) ∧ x-y ∈ C.rev.weight p (u+1)) ↔
    ∃ g, g ∈ C.pairIdeal q p w u ∧ x-y=C.t*g := by
  constructor
  · rintro ⟨e,h,k⟩
    obtain ⟨g,hg⟩ := C.par.ker (x-y) (by rw [map_sub,e,sub_self])
    rw [hg] at h k
    exact ⟨g,⟨C.par.colon C.hx hq h,C.par.colon C.hy hp k⟩,hg⟩
  · rintro ⟨g,⟨h,k⟩,e⟩
    rw [← sub_eq_zero,← map_sub,e,map_mul,C.par.vanish,zero_mul]
    exact ⟨rfl,raise _ _ _ _ h,raise _ _ _ _ k⟩

end
end EPI.Incidence.Coble.TwoWeights
