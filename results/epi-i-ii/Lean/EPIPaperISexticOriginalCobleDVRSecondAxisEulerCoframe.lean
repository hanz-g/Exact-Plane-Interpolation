import EPIPaperISexticOriginalCobleDVRSecondAmbientCoverByCentralPairs

/-! On a genuine affine of the original first Rees scheme, the Euler
correction of a normalized axis equation is a change of coordinates of
the same second centre. The comparison statement is in that actual
centre's square, and is used only on the true conductor-complement
overlap where the physical radius is a unit. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev A (U : (Y K v).affineOpens) := Γ(Y K v,U.val)
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U

theorem originalCobleDVRSecondCentre_axis_Euler_corrected_pair
    (r : OriginalCobleDVRSecondCentralPairIndex K v) (a c : A K v r.U)
    (ha : IsUnit a) (hproper : I K v r.U ≠ ⊤) :
    ∃ R : OriginalCobleDVRSecondCentralPairIndex K v,
      ∃ h : R.U=r.U,
      cast (congrArg (fun V : (Y K v).affineOpens => (A K v V : Type u)) h) R.tg.val =
        a*r.tg.val-c*r.tτ.val := by
  let U := r.U
  let A₀ := A K v U
  let J := I K v U
  let τ : A₀ := r.tτ.val
  let f : A₀ := r.tg.val
  let G := a*f-c*τ
  let P := Ideal.span (insert τ (Set.singleton G))
  let _ : IsDomain A₀ := r.domain
  have hτ : τ ∈ P := Ideal.subset_span (Set.mem_insert _ _)
  have hG : G ∈ P := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hGc : G∈J := J.sub_mem (J.mul_mem_left a r.tg.property.1) (J.mul_mem_left c r.tτ.property.1)
  have hAF : a*f∈P :=
    (congrArg (fun z : A₀ => z∈P) (sub_add_cancel (a*f) (c*τ))).mp
      (P.add_mem hG (P.mul_mem_left c hτ))
  have hfP : f∈P := (P.unit_mul_mem_iff_mem ha).mp hAF
  have hPair : J = P := by
    apply le_antisymm
    · refine (le_of_eq r.pair).trans ?_
      apply Ideal.span_le.mpr
      intro x hx
      rcases Set.mem_insert_iff.mp hx with hx | hx
      · exact (congrArg (fun z : A₀ => z∈P) hx).mpr hτ
      · exact (congrArg (fun z : A₀ => z∈P) (Set.mem_singleton_iff.mp hx)).mpr hfP
    · apply Ideal.span_le.mpr
      intro x hx
      rcases Set.mem_insert_iff.mp hx with hx | hx
      · exact (congrArg (fun z : A₀ => z∈J) hx).mpr r.tτ.property.1
      · exact (congrArg (fun z : A₀ => z∈J) (Set.mem_singleton_iff.mp hx)).mpr hGc
  let T := Ideal.span (Set.singleton τ)
  have rg : ∀ z : A₀, G*z∈T → z∈T := by
    intro z hz
    have h1 : c*τ*z∈T :=
      (congrArg (fun w : A₀ => w∈T) (mul_comm z (c*τ))).mp
        (T.mul_mem_left z (T.mul_mem_left c (Ideal.mem_span_singleton_self τ)))
    have h : G*z+c*τ*z = a*(f*z) := by dsimp only [G]; ring
    exact r.g_regular z ((T.unit_mul_mem_iff_mem ha).mp
      ((congrArg (fun w : A₀ => w∈T) h).mp (T.add_mem hz h1)))
  have hG₀ : G ≠ 0 := by
    intro h
    have h':G*(1:A₀)∈T := by rw [mul_one,h]; exact T.zero_mem
    have h1 : (1:A₀) ∈ J := (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr r.tτ.property.1)) (rg 1 h')
    exact hproper (J.eq_top_iff_one.mpr h1)
  let t : actualReesIndex J := ⟨G,hGc,hG₀⟩
  let R : OriginalCobleDVRSecondCentralPairIndex K v :=
    ⟨U,r.tτ,t,r.domain,r.tau_eq,hPair,rg,tau_regular_mod_seam τ G r.tτ.property.2 rg⟩
  exact ⟨R,rfl,rfl⟩

theorem originalCobleDVRSecondCentre_axis_Euler_compare_mod_square
    (U : (Y K v).affineOpens) (u G F τ α H a c : A K v U)
    (hu : IsUnit u) (hF : F ∈ I K v U) (hτ : τ ∈ I K v U)
    (he : α*F-u^2*G=τ*H)
    (ha : α-u^2*a ∈ I K v U) (hc : u^2*c-H ∈ I K v U) :
    G-(a*F-c*τ) ∈ (I K v U)^2 := by
  let J := I K v U
  have h₀ : (α-u^2*a)*F∈J^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul ha hF
  have h₁ : (u^2*c-H)*τ∈J^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hc hτ
  have he' : u^2*G=α*F-τ*H := by
    have h := congrArg (fun z : A K v U => α*F-z) he
    exact (sub_sub_cancel _ _).symm.trans h
  have h : u^2*(G-(a*F-c*τ)) = (α-u^2*a)*F+(u^2*c-H)*τ := by
    rw [mul_sub,he']
    ring
  exact ((J^2).unit_mul_mem_iff_mem (hu.pow 2)).mp ((congrArg
    (fun z : A K v U => z∈J^2) h).mpr ((J^2).add_mem h₀ h₁))

end EPIPaperISexticProj.E0AlgebraicSpecialization
