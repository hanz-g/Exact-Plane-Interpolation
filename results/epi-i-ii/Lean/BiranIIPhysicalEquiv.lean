import BiranIIPhysicalChart
import BiranIICechGluing

/-! The simultaneously modified atlas has exactly the section
    space occurring in the smooth interpolation theorem. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} {L ι ρ : Type*} [Field K] [CharZero K] [Uncountable K] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [Algebra.FiniteType K A] [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
  [IsFractionRing A L] (B : ρ → Type u) [∀ j, CommRing (B j)] [∀ j, Algebra K (B j)]
  [∀ j, Algebra (B j) L] [∀ j, IsScalarTower K (B j) L] [∀ j, Algebra.FiniteType K (B j)]
  (v : ρ → L) (hv : ∀ j, v j ≠ 0) [Fintype ι] [Nonempty ι]

theorem physical_equiv (n : ι → ℕ) (x : ι → A →ₐ[K] K)
    (hx : Function.Injective x) (sm : smoothLift K A)
    (dim : ∀ p : A →ₐ[K] K, dimensionTwo p)
    (t : framesCompatible (unmodifiedCover K A B v hv) (oldStalks K A B L)) :
    Nonempty (upstairs id (sideSections B K v) n x ≃ₗ[K] cechZero (physicalChart B v hv n x)) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨b,hb,hb',_⟩ := smooth_parameter (x i) (affine_separates (K := K)) sm dim
  obtain ⟨s,hs,_⟩ := isolate_pair x hx i (x i) (fun j hj e => hj (hx e.symm))
  let _ : Nonempty (physicalLabel B x L) := ⟨.inl ⟨(i,s,b),hs,hb,hb'⟩⟩
  rw [← physical_agrees B v hv n x hx sm dim (old_transition K A B v hv t)]
  exact cech_equiv _

abbrev physicalCentre (p : A →ₐ[K] K) (r : ℕ) :=
  cechZero (physicalChart B v hv (fun _ : Unit => r) (fun _ => p))

end
end BiranII
