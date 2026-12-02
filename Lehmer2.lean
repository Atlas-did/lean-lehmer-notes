import Mathlib

/-!
# Two-prime case of the Lehmer-type equation 2·φ(m) = m − 1

We prove that for distinct primes p, q, the equation 2·φ(pq) = pq − 1 has no solution.
Equivalently, m = pq is never a "Lehmer number with quotient 2".

The algebraic core is: 2(p−1)(q−1) = pq − 1  ⟺  (p−2)(q−2) = 1.
-/

theorem two_mul_totient_mul_ne_sub_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    2 * (p * q).totient ≠ p * q - 1 := by
  intro h
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq] at h
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hpq1 : ((p * q - 1 : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) - 1 := by
    have h1 : (1 : ℕ) ≤ p * q := by nlinarith
    omega
  have hZ : (2 : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) - 1) = (p : ℤ) * (q : ℤ) - 1 := by
    have hcast : ((2 * ((p - 1) * (q - 1)) : ℕ) : ℤ) = ((p * q - 1 : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at hcast
    rw [hp1, hq1, hpq1] at hcast
    linarith
  have hp2z : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
  have hq2z : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
  have hfac : ((p : ℤ) - 2) * ((q : ℤ) - 2) = 1 := by nlinarith
  have hpn : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
  have hqn : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
  have hnat : (p - 2) * (q - 2) = 1 := by
    have hcast : (((p - 2) * (q - 2) : ℕ) : ℤ) = (1 : ℤ) := by
      push_cast
      rw [hpn, hqn]
      exact hfac
    exact_mod_cast hcast
  have hp_eq : p - 2 = 1 := Nat.dvd_one.mp ⟨q - 2, hnat.symm⟩
  have hq_eq : q - 2 = 1 := Nat.dvd_one.mp ⟨p - 2, by rw [mul_comm]; exact hnat.symm⟩
  have hp3 : p = 3 := by omega
  have hq3 : q = 3 := by omega
  exact hne (by omega)

/-- Odd-prime form of the OEIS statement: for distinct *odd* primes p, q,
the totient of pq is never (pq - 1) / 2. -/
theorem totient_mul_ne_half_pred_odd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) :
    (p * q).totient ≠ (p * q - 1) / 2 := by
  intro h
  have hpqodd : (p * q) % 2 = 1 := by
    rw [Nat.mul_mod, hpodd, hqodd]
  have h2 : 2 * (p * q).totient = p * q - 1 := by
    rw [h]
    omega
  exact two_mul_totient_mul_ne_sub_one hp hq hne h2
