import EPIEllipticTateLinePencil

/-! Multiplication by a pencil as the image of a linear map. The cross relation is valid also in a ring of finite jets with nilpotents. -/
namespace EPI.Elliptic.ProductTest
noncomputable section
set_option autoImplicit false
open LinearMap Module
open scoped Pointwise
variable {S R : Type*} [Field S] [CommRing R] [Algebra S R]
  {U V P W : Submodule S R} {a b : R} {d : ℕ}

def cross (V : Submodule S R) (a b : R) : V × V →ₗ[S] R :=
  (((LinearMap.mul S R) a).comp V.subtype).coprod (((LinearMap.mul S R) b).comp V.subtype)

theorem cross_range (e : P = Submodule.span S {a,b}) (V : Submodule S R) :
    P * V ≤ LinearMap.range (cross V a b) := by
  subst P
  apply Submodule.mul_le.mpr
  intro x h y k
  obtain ⟨r,s,rfl⟩ := Submodule.mem_span_pair.mp h
  refine ⟨(r • (⟨y,k⟩ : V),s • (⟨y,k⟩ : V)),?_⟩
  change a * (r • y) + b * (s • y) = _
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm]

def syzygy (p : P * U ≤ V) (h : a ∈ P) (k : b ∈ P) : U →ₗ[S] V × V :=
  ((((LinearMap.mul S R) b).comp U.subtype).codRestrict V
    (fun x => p (Submodule.mul_mem_mul k x.property))).prod
      ((-((LinearMap.mul S R) a).comp U.subtype).codRestrict V
        (fun x => V.neg_mem (p (Submodule.mul_mem_mul h x.property))))

theorem syzygy_injective (p : P * U ≤ V) (h : a ∈ P) (k : b ∈ P) (ha : IsUnit a) :
    Function.Injective (syzygy p h k) := by
  intro x y e
  apply Subtype.ext
  apply ha.mul_right_inj.mp
  apply neg_injective
  exact congrArg (fun z : V × V => (z.2 : R)) e

theorem syzygy_cross (p : P * U ≤ V) (h : a ∈ P) (k : b ∈ P) :
    LinearMap.range (syzygy p h k) ≤ LinearMap.ker (cross V a b) := by
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker]
  change a * (b * (x:R)) + b * (-(a * (x:R))) = 0
  ring

end
end EPI.Elliptic.ProductTest
