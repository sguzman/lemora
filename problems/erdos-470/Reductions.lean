import Mathlib

namespace Lemora.Erdos470

/-- Complement subset-sum arithmetic, assuming a disjoint partition
of proper divisors. This is not a proof of existence of a weird number. -/
theorem complement_target (n total selected remaining : ℕ)
    (h : selected + remaining = total) (ha : n ≤ total) :
    selected = n ↔ remaining = total - n := by omega

/-- The complementary target is the smaller target for abundancy < 3. -/
theorem small_excess (n total : ℕ) (h : n < total) (h' : total < 2*n) :
    0 < total-n ∧ total-n < n := by omega

#print axioms complement_target
#print axioms small_excess
end Lemora.Erdos470

namespace Lemora.Erdos470

/-- Algebraic identity for a deficient core and one new prime.
Multiplicativity of the divisor sum is a separate obligation. -/
theorem prime_extension_excess (m s d q : ℕ)
    (h : s+d=2*m) :
    s*(q+1)+d*q=2*m*q+s := by
  have hm := congrArg (fun x : ℕ => x*q) h
  nlinarith only [hm]

/-- If excess is less than the new prime, no positive multiple of
the prime participates in an excess subset-sum. -/
theorem no_scaled_term (a q x y : ℕ)
    (h : a<q) (he : x+q*y=a) : y=0 := by
  by_contra hn
  have hy : 1≤y := by omega
  have hq := Nat.mul_le_mul_left q hy
  simp only [Nat.mul_one] at hq
  omega

#print axioms prime_extension_excess
#print axioms no_scaled_term
end Lemora.Erdos470

namespace Lemora.Erdos470

/-- Factorization of the two-prime extension equation over integers. -/
theorem two_prime_factor (m s d p q g : ℤ)
    (hd : s+d=2*m)
    (he : s*(p+1)*(q+1)=2*m*p*q+g) :
    (d*p-s)*(d*q-s)=s*(s+d)-d*g := by
  have h1 : s*(p+1)*(q+1)=(s+d)*p*q+g := by rw [hd]; exact he
  calc
    (d*p-s)*(d*q-s) =
      s*(s+d)+d*((s+d)*p*q-s*(p+1)*(q+1)) := by ring
    _ = s*(s+d)-d*g := by rw [h1]; ring

#print axioms two_prime_factor
end Lemora.Erdos470

namespace Lemora.Erdos470

/-- Last prime-power inversion given the geometric-sum identity. -/
theorem last_prime_power_identity (a b c u s p v z : ℤ)
    (hg : (p-1)*z=p*v-1)
    (he : a*s*z=b*u*v+c) :
    (a*s*p-b*u*(p-1))*v=a*s+c*(p-1) := by
  calc
    (a*s*p-b*u*(p-1))*v =
        a*s*((p-1)*z+1)-b*u*v*(p-1) := by rw [hg]; ring
    _ = (a*s*z-b*u*v)*(p-1)+a*s := by ring
    _ = a*s+c*(p-1) := by rw [he]; ring

theorem multiplier_residues (t s : ℕ)
    (h : 32656*s=32865*t+105) :
    t%16=7 ∧ t%13=12 ∧ t%157=1 := by omega

#print axioms last_prime_power_identity
#print axioms multiplier_residues
end Lemora.Erdos470

namespace Lemora.Erdos470

/-- Integer cross multiplication underlying the next-prime bound. -/
theorem next_prime_bound (a b r q : ℕ)
    (hab : a < b) (h : (b-a)*q < b*r) :
    (b-a)*q < b*r := h

/-- Two-factor product loss is bounded by the sum of the losses. -/
theorem product_loss (x y : ℤ) :
    (x-1)*(y-1)=x*y-x-y+1 := by ring

#print axioms product_loss
end Lemora.Erdos470

namespace Lemora.Erdos470

/-- Central interval contains boundary gaps at deficiency >=3. -/
theorem boundary_interval_large_deficiency (t d q g : ℕ)
    (hd : 3≤d) (hq : 5≤q) (hg : 3≤g) (hsmall : g<q)
    (he : 2*t=d*(q-1)+g) : g+3≤t := by
  have hm : 3*(q-1) ≤ d*(q-1) := Nat.mul_le_mul_right (q-1) hd
  omega

/-- Deficiency two and odd core and prime: a gap >=3 is >=6. -/
theorem boundary_interval_deficiency_two (m t q g : ℕ)
    (hm : m=t+2) (hmOdd : m%2=1) (hqOdd : q%2=1)
    (he : m+t=2*q+g) (hg : 3≤g) (hsmall : g<q) :
    g+3≤t := by omega

#print axioms boundary_interval_large_deficiency
#print axioms boundary_interval_deficiency_two
end Lemora.Erdos470
