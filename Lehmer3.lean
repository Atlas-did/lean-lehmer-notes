import Mathlib

/-! Three distinct primes never satisfy 2(p-1)(q-1)(r-1) = pqr - 1. -/

theorem lehmer_three_key {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : 2 * ((p - 1) * (q - 1) * (r - 1)) = p * q * r - 1) :
    ((r : ℤ) - 2) * (((p : ℤ) - 2) * ((q : ℤ) - 2) - 2) = 2 * (p : ℤ) + 2 * (q : ℤ) - 3 := by
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    have := hp.two_le
    omega
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    have := hq.two_le
    omega
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    have := hr.two_le
    omega
  have hple : (1 : ℕ) ≤ p * q * r := by
    have h1 : 2 * 2 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    have h2 : 2 * 2 * 2 ≤ p * q * r := Nat.mul_le_mul h1 hr.two_le
    omega
  have hpqr : ((p * q * r : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) * (r : ℤ) := by
    push_cast
    ring
  have h1 : ((2 * ((p - 1) * (q - 1) * (r - 1)) : ℕ) : ℤ) = ((p * q * r - 1 : ℕ) : ℤ) := by
    exact_mod_cast h
  rw [Nat.cast_sub hple, hpqr] at h1
  push_cast at h1
  rw [hp1, hq1, hr1] at h1
  nlinarith [h1]

theorem lehmer_three_primes_ne {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    2 * ((p - 1) * (q - 1) * (r - 1)) ≠ p * q * r - 1 := by
  intro h
  have key := lehmer_three_key hp hq hr h
  have hp2 : p ≠ 2 := by
    intro e
    subst e
    omega
  have hq2 : q ≠ 2 := by
    intro e
    subst e
    omega
  have hr2 : r ≠ 2 := by
    intro e
    subst e
    omega
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    omega
  rcases eq_or_ne p 3 with hp3eq | hpne3
  · -- case p = 3: reduce to (q-4)(r-4) = 11
    subst hp3eq
    have hkey2 : ((r : ℤ) - 2) * ((q : ℤ) - 4) = 2 * (q : ℤ) + 3 := by
      have k := key
      norm_num at k
      nlinarith [k]
    have h11 : ((q : ℤ) - 4) * ((r : ℤ) - 4) = 11 := by
      nlinarith [hkey2]
    have hr3z : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr3
    have hq5 : 5 ≤ q := by
      rcases Nat.eq_or_lt_of_le hq3 with h3 | h3
      · subst h3
        have k := hkey2
        norm_num at k
        nlinarith [k, hr3z]
      · have hodd : q % 2 = 1 := by
          rcases hq.eq_two_or_odd' with h2 | ho
          · exact absurd h2 hq2
          · exact Nat.odd_iff.mp ho
        omega
    have hq4 : (1 : ℤ) ≤ (q : ℤ) - 4 := by
      have : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq5
      linarith
    have hr4 : (1 : ℤ) ≤ (r : ℤ) - 4 := by
      have hpos : (0 : ℤ) < (r : ℤ) - 4 := by nlinarith [h11, hq4]
      linarith
    have hqbound : q ≤ 15 := by
      have hle : (q : ℤ) - 4 ≤ 11 := by nlinarith [h11, hr4, hq4]
      omega
    have hrbound : r ≤ 15 := by
      have hle : (r : ℤ) - 4 ≤ 11 := by nlinarith [h11, hq4, hr4]
      omega
    have hr5 : 5 ≤ r := by
      have hrne3 : r ≠ 3 := by
        intro e
        subst e
        exact hpr rfl
      have hodd : r % 2 = 1 := by
        rcases hr.eq_two_or_odd' with h2 | ho
        · exact absurd h2 hr2
        · exact Nat.odd_iff.mp ho
      omega
    interval_cases q <;> interval_cases r <;> try omega
    · norm_num at hr
    · norm_num at hq
  · rcases eq_or_ne q 3 with hq3eq | hqne3
    · -- case q = 3, symmetric
      subst hq3eq
      have hkey2 : ((r : ℤ) - 2) * ((p : ℤ) - 4) = 2 * (p : ℤ) + 3 := by
        have k := key
        norm_num at k
        nlinarith [k]
      have h11 : ((p : ℤ) - 4) * ((r : ℤ) - 4) = 11 := by
        nlinarith [hkey2]
      have hr3z : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr3
      have hp5 : 5 ≤ p := by
        rcases Nat.eq_or_lt_of_le hp3 with h3 | h3
        · subst h3
          have k := hkey2
          norm_num at k
          nlinarith [k, hr3z]
        · have hodd : p % 2 = 1 := by
            rcases hp.eq_two_or_odd' with h2 | ho
            · exact absurd h2 hp2
            · exact Nat.odd_iff.mp ho
          omega
      have hp4 : (1 : ℤ) ≤ (p : ℤ) - 4 := by
        have : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
        linarith
      have hr4 : (1 : ℤ) ≤ (r : ℤ) - 4 := by
        have hpos : (0 : ℤ) < (r : ℤ) - 4 := by nlinarith [h11, hp4]
        linarith
      have hpbound : p ≤ 15 := by
        have hle : (p : ℤ) - 4 ≤ 11 := by nlinarith [h11, hr4, hp4]
        omega
      have hrbound : r ≤ 15 := by
        have hle : (r : ℤ) - 4 ≤ 11 := by nlinarith [h11, hp4, hr4]
        omega
      have hr5 : 5 ≤ r := by
        have hrne3 : r ≠ 3 := by
          intro e
          subst e
          exact hqr rfl
        have hodd : r % 2 = 1 := by
          rcases hr.eq_two_or_odd' with h2 | ho
          · exact absurd h2 hr2
          · exact Nat.odd_iff.mp ho
        omega
      interval_cases p <;> interval_cases r <;> try omega
      · norm_num at hr
      · norm_num at hp
    · -- p, q ≥ 5
      have hp5 : 5 ≤ p := by
        rcases Nat.eq_or_lt_of_le hp3 with h3 | h3
        · subst h3
          exact absurd rfl hpne3
        · have hodd : p % 2 = 1 := by
            rcases hp.eq_two_or_odd' with h2 | ho
            · exact absurd h2 hp2
            · exact Nat.odd_iff.mp ho
          omega
      have hq5 : 5 ≤ q := by
        rcases Nat.eq_or_lt_of_le hq3 with h3 | h3
        · subst h3
          exact absurd rfl hqne3
        · have hodd : q % 2 = 1 := by
            rcases hq.eq_two_or_odd' with h2 | ho
            · exact absurd h2 hq2
            · exact Nat.odd_iff.mp ho
          omega
      have hr2z : (1 : ℤ) ≤ (r : ℤ) - 2 := by
        have : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr3
        linarith
      have hpz : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
      have hqz : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq5
      have hrhs : (0 : ℤ) < 2 * (p : ℤ) + 2 * (q : ℤ) - 3 := by linarith
      have hD : ((r : ℤ) - 2) * (((p : ℤ) - 2) * ((q : ℤ) - 2) - 2) = 2 * (p : ℤ) + 2 * (q : ℤ) - 3 := key
      have hDpos : (1 : ℤ) ≤ ((p : ℤ) - 2) * ((q : ℤ) - 2) - 2 := by
        by_contra hcon
        have hDle : ((p : ℤ) - 2) * ((q : ℤ) - 2) - 2 ≤ 0 := by omega
        nlinarith [hD, hr2z, hDle, hrhs]
      have hprodle : ((p : ℤ) - 4) * ((q : ℤ) - 4) ≤ 13 := by
        have hDle : ((p : ℤ) - 2) * ((q : ℤ) - 2) - 2 ≤ 2 * (p : ℤ) + 2 * (q : ℤ) - 3 := by
          nlinarith [hD, hr2z, hDpos]
        nlinarith [hDle]
      have hp4z : (1 : ℤ) ≤ (p : ℤ) - 4 := by linarith
      have hq4z : (1 : ℤ) ≤ (q : ℤ) - 4 := by linarith
      have hp_le : p ≤ 17 := by
        have hle : (p : ℤ) - 4 ≤ 13 := by nlinarith [hprodle, hq4z, hp4z]
        omega
      have hq_le : q ≤ 17 := by
        have hle : (q : ℤ) - 4 ≤ 13 := by nlinarith [hprodle, hp4z, hq4z]
        omega
      interval_cases p <;> interval_cases q <;> try omega
      all_goals (first | (norm_num at hp; done) | (norm_num at hq; done))

/-- Totient form: three distinct primes never satisfy 2·φ(pqr) = pqr − 1. -/
theorem totient_three_primes_ne {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    2 * (p * q * r).totient ≠ p * q * r - 1 := by
  intro h
  have hcop1 : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop2 : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr
  have hcop3 : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  have hmul : Nat.Coprime (p * q) r := hcop2.mul_left hcop3
  rw [Nat.totient_mul hmul, Nat.totient_mul hcop1, Nat.totient_prime hp,
    Nat.totient_prime hq, Nat.totient_prime hr] at h
  exact lehmer_three_primes_ne hp hq hr hpq hpr hqr h
