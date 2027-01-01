import EPIPaperISexticOriginalCobleDVRSecondAxisEulerCoframe

/-! On the true conductor complement the original physical radius need
only be a unit in the affine centre quotient. That suffices to cancel its
square on the original conormal module. Thus no arbitrary choice of an
ambient unit lift is needed to compare the native original sextic frame. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u

private theorem mul_mem_ideal_square_cancel_quotient_unit
    {R : Type u} [CommRing R] (I : Ideal R) (u z : R)
    (hu : IsUnit (Ideal.Quotient.mk I u)) (hz : z∈I) (h : u*z∈I^2) : z∈I^2 := by
  let q := Ideal.Quotient.mk I
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective a
  have hZ : q (1-b*u)=0 := by
    rw [map_sub,map_one,map_mul,hb,mul_comm a,ha,sub_self]
  have hB : 1-b*u∈I := Ideal.Quotient.eq_zero_iff_mem.mp hZ
  have h₀ : (1-b*u)*z∈I^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hB hz
  have h₁ : b*(u*z)∈I^2 := (I^2).mul_mem_left b h
  have he : (1-b*u)*z+b*(u*z)=z := by ring
  exact (congrArg (fun t : R => t∈I^2) he).mp ((I^2).add_mem h₀ h₁)

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev A (U : (Y K v).affineOpens) := Γ(Y K v,U.val)
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev q (U : (Y K v).affineOpens) := Ideal.Quotient.mk (I K v U)

theorem originalCobleDVRSecond_conductor_complement_native_coframe
    (U : (Y K v).affineOpens) (u G F₀ F₁ τ α H a c r : A K v U)
    (p b₀ b₁ : A K v U ⧸ I K v U)
    (hu : q K v U u=p) (hp : IsUnit p)
    (hG : G∈I K v U) (h₀ : F₀∈I K v U) (h₁ : F₁∈I K v U) (hτ : τ∈I K v U)
    (hF : F₁=r^6*F₀) (hE : α*F₀-u^2*G=τ*H)
    (hα : q K v U α=b₀^6) (hr : b₁*q K v U r=b₀)
    (ha : (q K v U a)*p^2=b₁^6) (hc : q K v U H=p^2*q K v U c) :
    G-(a*F₁-c*τ)∈(I K v U)^2 := by
  let J := I K v U
  let Q := q K v U
  have hNorm : Q (u^2*(a*r^6))=Q α := by
    calc
      _ = (Q u)^2*(Q a*(Q r)^6) := by rw [map_mul,map_pow,map_mul,map_pow]
      _ = (Q a*p^2)*(Q r)^6 := by rw [hu]; ring
      _ = (b₁*Q r)^6 := by rw [ha,mul_pow]
      _ = Q α := (congrArg (·^6) hr).trans hα.symm
  have hCorrection : Q (u^2*c)=Q H :=
    (map_mul Q _ _).trans ((congrArg (fun z => z*Q c) (map_pow Q u 2)).trans
      ((congrArg (fun z => z^2*Q c) hu).trans hc.symm))
  have hα' : α-u^2*(a*r^6)∈J := Ideal.Quotient.eq_zero_iff_mem.mp
    ((map_sub Q _ _).trans (sub_eq_zero.mpr hNorm.symm))
  have hc' : u^2*c-H∈J := Ideal.Quotient.eq_zero_iff_mem.mp
    ((map_sub Q _ _).trans (sub_eq_zero.mpr hCorrection))
  have hU : IsUnit (Q (u^2)) := (congrArg IsUnit (map_pow Q _ _)).mpr
    ((congrArg (fun z => IsUnit (z^2)) hu).mpr (hp.pow 2))
  have hZ : G-(a*F₁-c*τ)∈J :=
    J.sub_mem hG (J.sub_mem (J.mul_mem_left a h₁) (J.mul_mem_left c hτ))
  have hVE : u^2*G=α*F₀-τ*H :=
    (sub_sub_cancel _ _).symm.trans (congrArg (fun z => α*F₀-z) hE)
  have hId : u^2*(G-(a*F₁-c*τ)) =
      (α-u^2*(a*r^6))*F₀+(u^2*c-H)*τ := by
    rw [mul_sub,hVE,hF]
    ring
  have hSq : (α-u^2*(a*r^6))*F₀+(u^2*c-H)*τ∈J^2 := by
    rw [pow_two]
    exact (J*J).add_mem (Ideal.mul_mem_mul hα' h₀) (Ideal.mul_mem_mul hc' hτ)
  exact mul_mem_ideal_square_cancel_quotient_unit J (u^2) (G-(a*F₁-c*τ))
    hU hZ ((congrArg (fun z : A K v U => z∈J^2) hId).mpr hSq)

end EPIPaperISexticProj.E0AlgebraicSpecialization
