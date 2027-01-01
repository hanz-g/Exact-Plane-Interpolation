import Mathlib.Tactic.Ring

/-! Numerator of the Hessian discriminant of the explicit original sextic
on the original affine chart. Pure ring identities; no residue-field
map from a characteristic-zero receiver is assumed. -/
noncomputable section
namespace EPIPaperISexticProj
universe u
variable {R : Type u} [CommRing R]

def literalSexticHessUU (u v : R) : R :=
  2*v^4 - 20*62742241*u^3 + 6*64825464*u*v

def literalSexticHessUV (u v : R) : R :=
  8*u*v^3 + 3*64825464*u^2 - 2*2083136*v

def literalSexticHessVV (u v : R) : R :=
  12*u^2*v^2 - 20*v^3 - 2*2083136*u

def literalSexticHessDiscriminant (u v : R) : R :=
  (literalSexticHessUV u v)^2 - literalSexticHessUU u v * literalSexticHessVV u v

private def scaledUU (t b c : R) : R :=
  2*c^4 - 20*62742241*t*b^3 + 6*64825464*t*b*c

private def scaledUV (t b c : R) : R :=
  8*b*c^3 + 3*64825464*t*b^2 - 2*2083136*t*c

private def scaledVV (t b c : R) : R :=
  12*b^2*c^2 - 20*c^3 - 2*2083136*t*b

def literalSexticHessNumerator (t : R) : R :=
  (scaledUV t (t+1) (89*t+1))^2 -
    scaledUU t (t+1) (89*t+1) * scaledVV t (t+1) (89*t+1)

theorem literalSexticHessNumerator_map {S : Type*} [CommRing S] (f : R →+* S) (t : R) :
    f (literalSexticHessNumerator t) = literalSexticHessNumerator (f t) := by
  simp only [literalSexticHessNumerator, scaledUU, scaledUV, scaledVV,
    map_pow, map_mul, map_add, map_sub, map_one, map_ofNat]

theorem literalSexticHessDiscriminant_clear (a u v : R)
    (hu : u*a = a^5+1) (hv : v*a^2 = 89*a^5+1) :
    literalSexticHessDiscriminant u v * a^14 = literalSexticHessNumerator (a^5) := by
  have huu : literalSexticHessUU u v * a^8 =
      scaledUU (a^5) (u*a) (v*a^2) := by
    unfold literalSexticHessUU scaledUU
    ring
  have huv : literalSexticHessUV u v * a^7 =
      scaledUV (a^5) (u*a) (v*a^2) := by
    unfold literalSexticHessUV scaledUV
    ring
  have hvv : literalSexticHessVV u v * a^6 =
      scaledVV (a^5) (u*a) (v*a^2) := by
    unfold literalSexticHessVV scaledVV
    ring
  calc
    literalSexticHessDiscriminant u v * a^14 =
        (literalSexticHessUV u v * a^7)^2 -
          (literalSexticHessUU u v * a^8) * (literalSexticHessVV u v * a^6) := by
      unfold literalSexticHessDiscriminant
      ring
    _ = literalSexticHessNumerator (a^5) := by
      rw [huu, huv, hvv, hu, hv, literalSexticHessNumerator]

end EPIPaperISexticProj
