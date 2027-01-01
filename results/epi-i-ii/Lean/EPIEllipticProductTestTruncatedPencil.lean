import EPIEllipticProductTestAbsoluteOrder

/-! Scalar extension and quotienting by the jet ideal respect products of entire spaces. Linear combinations are taken in the target field. -/
namespace EPI.Elliptic.ProductTest
noncomputable section
set_option autoImplicit false
open PowerSeries LinearMap Module TateLine
open scoped TensorProduct Classical Pointwise
variable {K S : Type*} [Field K] [Field S] [Algebra K S]
    {V : Type*} [AddCommGroup V] [Module K V] {r : ℕ}
    {U W : Submodule K (PowerSeries K)}

theorem extend_product (S : Type*) [Field S] [Algebra K S]
    (U W : Submodule K (PowerSeries K)) :
    extendedLine S (U * W) = extendedLine S U * extendedLine S W := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨x,h,rfl⟩
    refine Submodule.mul_induction_on (C:=fun z => PowerSeries.map (algebraMap K S) z ∈
      extendedLine S U * extendedLine S W) h ?_ ?_
    · intro x h y k
      rw [map_mul]
      exact Submodule.mul_mem_mul (Submodule.subset_span ⟨x,h,rfl⟩) (Submodule.subset_span ⟨y,k,rfl⟩)
    · intro x y h k
      rw [map_add]
      exact Submodule.add_mem _ h k
  unfold extendedLine
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨x,h,rfl⟩,_,⟨y,k,rfl⟩,rfl⟩
  exact Submodule.subset_span ⟨x*y,Submodule.mul_mem_mul h k,map_mul _ _ _⟩

abbrev JetRing (S : Type*) [Field S] (r : ℕ) :=
  PowerSeries S ⧸ Ideal.span {(X : PowerSeries S)^r}

def project (S : Type*) [Field S] (r : ℕ) : PowerSeries S →ₐ[S] JetRing S r :=
  Ideal.Quotient.mkₐ S _

theorem project_zero (f : PowerSeries S) : project S r f = 0 ↔ X^r ∣ f :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

def slice (S : Type*) [Field S] [Algebra K S] (r : ℕ) (U : Submodule K (PowerSeries K)) :=
  (extendedLine S U).map (project S r).toLinearMap

theorem slice_product (S : Type*) [Field S] [Algebra K S] (r : ℕ)
    (U W : Submodule K (PowerSeries K)) :
    slice S r U * slice S r W = slice S r (U*W) := by
  rw [slice,slice,slice,extend_product,Submodule.map_mul]

end
end EPI.Elliptic.ProductTest
