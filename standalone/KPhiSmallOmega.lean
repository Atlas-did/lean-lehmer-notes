import Mathlib

/-! Standalone export of the positive-integer omega-at-most-five Lehmer result. -/

set_option maxHeartbeats 1000000

/- Source: Lehmer2.lean -/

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


/- Source: Lehmer3.lean -/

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


/- Source: Lehmer4.lean -/

/-! Four distinct primes never satisfy 2(p-1)(q-1)(r-1)(s-1) = pqrs - 1 (ordered form). -/

set_option maxHeartbeats 1000000

theorem lehmer_four_key {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (h : 2 * ((p - 1) * (q - 1) * (r - 1) * (s - 1)) = p * q * r * s - 1) :
    ((s : ℤ) - 1) * (2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) - (p : ℤ) * (q : ℤ) * (r : ℤ))
      = (p : ℤ) * (q : ℤ) * (r : ℤ) - 1 := by
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    have := hp.two_le
    omega
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    have := hq.two_le
    omega
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    have := hr.two_le
    omega
  have hs1 : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by
    have := hs.two_le
    omega
  have hple : (1 : ℕ) ≤ p * q * r * s := by
    have h1 : 2 * 2 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    have h2 : 2 * 2 * 2 ≤ p * q * r := Nat.mul_le_mul h1 hr.two_le
    have h3 : 2 * 2 * 2 * 2 ≤ p * q * r * s := Nat.mul_le_mul h2 hs.two_le
    omega
  have hpqrs : ((p * q * r * s : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) := by
    push_cast
    ring
  have h1 : ((2 * ((p - 1) * (q - 1) * (r - 1) * (s - 1)) : ℕ) : ℤ)
      = ((p * q * r * s - 1 : ℕ) : ℤ) := by
    exact_mod_cast h
  rw [Nat.cast_sub hple, hpqrs] at h1
  push_cast at h1
  rw [hp1, hq1, hr1, hs1] at h1
  nlinarith [h1]

lemma two_mul_ne_sub_one_of_two_dvd {A B : ℕ} (hB : 2 ∣ B) (hBpos : 0 < B)
    (h : 2 * A = B - 1) : False := by
  obtain ⟨c, hc⟩ := hB
  have h1 : B = 2 * A + 1 := by omega
  rw [h1] at hc
  omega

theorem lehmer_four_ordered {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    2 * ((p - 1) * (q - 1) * (r - 1) * (s - 1)) ≠ p * q * r * s - 1 := by
  intro h
  have hp2 : p ≠ 2 := by
    intro e
    subst e
    exact two_mul_ne_sub_one_of_two_dvd ⟨q * r * s, by ring⟩ (by have a1 := hq.pos; have a2 := hr.pos; have a3 := hs.pos; positivity) h
  have hq2 : q ≠ 2 := by
    intro e
    subst e
    exact two_mul_ne_sub_one_of_two_dvd ⟨p * r * s, by ring⟩ (by have a1 := hp.pos; have a2 := hr.pos; have a3 := hs.pos; positivity) h
  have hr2 : r ≠ 2 := by
    intro e
    subst e
    exact two_mul_ne_sub_one_of_two_dvd ⟨p * q * s, by ring⟩ (by have a1 := hp.pos; have a2 := hq.pos; have a3 := hs.pos; positivity) h
  have hs2 : s ≠ 2 := by
    intro e
    subst e
    exact two_mul_ne_sub_one_of_two_dvd ⟨p * q * r, by ring⟩ (by have a1 := hp.pos; have a2 := hq.pos; have a3 := hr.pos; positivity) h
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hs3 : 3 ≤ s := by have := hs.two_le; omega
  have hpz : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
  have hqz : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq3
  have hrz : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr3
  have hsz : (3 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs3
  have key := lehmer_four_key hp hq hr hs h
  have hDexp : (2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) - (p : ℤ) * (q : ℤ) * (r : ℤ))
      = (r : ℤ) * ((p : ℤ) * (q : ℤ) - 2 * (p : ℤ) - 2 * (q : ℤ) + 2)
        - 2 * (p : ℤ) * (q : ℤ) + 2 * (p : ℤ) + 2 * (q : ℤ) - 2 := by ring
  rw [hDexp] at key
  set D : ℤ := (r : ℤ) * ((p : ℤ) * (q : ℤ) - 2 * (p : ℤ) - 2 * (q : ℤ) + 2)
        - 2 * (p : ℤ) * (q : ℤ) + 2 * (p : ℤ) + 2 * (q : ℤ) - 2 with hDdef
  have hP : (0 : ℤ) < (p : ℤ) * (q : ℤ) * (r : ℤ) := by
    have h1 : (0 : ℤ) < (p : ℤ) * (q : ℤ) := mul_pos (by linarith) (by linarith)
    exact mul_pos h1 (by linarith)
  have hDpos : 0 < D := by
    by_contra hle
    push_neg at hle
    have h1 : ((s : ℤ) - 1) * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
    nlinarith [key, h1, hP]
  have hoddS : s % 2 = 1 := by
    rcases hs.eq_two_or_odd' with h2 | ho
    · exact absurd h2 hs2
    · exact Nat.odd_iff.mp ho
  have hoddR : r % 2 = 1 := by
    rcases hr.eq_two_or_odd' with h2 | ho
    · exact absurd h2 hr2
    · exact Nat.odd_iff.mp ho
  have hsr : (r : ℤ) + 2 ≤ (s : ℤ) := by omega
  have hDlt : D < (p : ℤ) * (q : ℤ) := by
    have h1 : ((r : ℤ) + 1) * D ≤ ((s : ℤ) - 1) * D := by nlinarith
    rw [key] at h1
    have h2 : (p : ℤ) * (q : ℤ) * (r : ℤ) ≤ (p : ℤ) * (q : ℤ) * ((r : ℤ) + 1) := by nlinarith
    have h3 : (0 : ℤ) < (r : ℤ) + 1 := by linarith
    nlinarith [h1, h2]
  have hcpos : 0 < (p : ℤ) * (q : ℤ) - 2 * (p : ℤ) - 2 * (q : ℤ) + 2 := by nlinarith
  have hquad : (q : ℤ) ^ 2 * ((p : ℤ) - 2) - (q : ℤ) * (5 * (p : ℤ) - 4) + (2 * (p : ℤ) - 2) < 0 := by
    have h1 : (q : ℤ) * ((p : ℤ) * (q : ℤ) - 2 * (p : ℤ) - 2 * (q : ℤ) + 2)
        < (r : ℤ) * ((p : ℤ) * (q : ℤ) - 2 * (p : ℤ) - 2 * (q : ℤ) + 2) := by nlinarith
    have h2 : (r : ℤ) * ((p : ℤ) * (q : ℤ) - 2 * (p : ℤ) - 2 * (q : ℤ) + 2)
        < 3 * (p : ℤ) * (q : ℤ) - 2 * (p : ℤ) - 2 * (q : ℤ) + 2 := by nlinarith [hDlt]
    nlinarith [h1, h2]
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd' with h2 | ho
    · exact absurd h2 hp2
    · exact Nat.odd_iff.mp ho
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd' with h2 | ho
    · exact absurd h2 hq2
    · exact Nat.odd_iff.mp ho
  have hq_ge : (q : ℤ) ≥ (p : ℤ) + 2 := by
    have h : q ≥ p + 2 := by omega
    exact_mod_cast h
  have hp3eq : p = 3 := by
    by_contra hpne
    have hp5 : 5 ≤ p := by omega
    have hp5z : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
    have hbracket : 0 ≤ ((p : ℤ) - 2) * (q : ℤ) - 5 * (p : ℤ) + 4 := by nlinarith
    have hqnn : 0 ≤ (q : ℤ) := by linarith
    have hprod : 0 ≤ (q : ℤ) * (((p : ℤ) - 2) * (q : ℤ) - 5 * (p : ℤ) + 4) :=
      mul_nonneg hqnn hbracket
    have hp2z : (8 : ℤ) ≤ 2 * (p : ℤ) - 2 := by linarith
    nlinarith [hquad, hprod, hp2z]
  subst hp3eq
  have hq_lt : (q : ℤ) ≤ 10 := by
    by_contra hgt
    push_neg at hgt
    have hq11 : (11 : ℤ) ≤ (q : ℤ) := by linarith
    have hprod : 0 ≤ (q : ℤ) * ((q : ℤ) - 11) := mul_nonneg (by linarith) (by linarith)
    nlinarith [hquad, hprod]
  have hq_le10 : q ≤ 10 := by exact_mod_cast hq_lt
  have hq57 : q = 5 ∨ q = 7 := by
    interval_cases q <;> first | (norm_num at hq; done) | (norm_num; done)
  rcases hq57 with hq5 | hq7
  · subst hq5
    have hD5 : D = (r : ℤ) - 16 := by
      rw [hDdef]
      ring
    have hr17 : (17 : ℤ) ≤ (r : ℤ) := by
      have h := hDpos
      rw [hD5] at h
      linarith
    have hr30 : (r : ℤ) ≤ 30 := by
      have h := hDlt
      rw [hD5] at h
      simp at h
      linarith
    have hr17' : 17 ≤ r := by exact_mod_cast hr17
    have hr30' : r ≤ 30 := by exact_mod_cast hr30
    interval_cases r <;> try omega
    have hsv : s = 255 := by omega
    subst hsv
    norm_num at hs
  · subst hq7
    have hD7 : D = 3 * (r : ℤ) - 24 := by
      rw [hDdef]
      ring
    have hr9 : (9 : ℤ) ≤ (r : ℤ) := by
      have h := hDpos
      rw [hD7] at h
      linarith
    have hr14 : (r : ℤ) ≤ 14 := by
      have h := hDlt
      rw [hD7] at h
      simp at h
      linarith
    have hr9' : 9 ≤ r := by exact_mod_cast hr9
    have hr14' : r ≤ 14 := by exact_mod_cast hr14
    interval_cases r <;> omega


/- Source: Lehmer5.lean -/

/-! Necessary identities for the five-distinct-prime Lehmer equation. -/

set_option maxHeartbeats 1000000

theorem lehmer_five_key {p q r s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (h : 2 * ((p - 1) * (q - 1) * (r - 1) * (s - 1) * (t - 1))
      = p * q * r * s * t - 1) :
    ((t : ℤ) - 1) *
      (2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)
        - (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ))
      = (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) - 1 := by
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    have := hp.two_le
    omega
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    have := hq.two_le
    omega
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    have := hr.two_le
    omega
  have hs1 : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by
    have := hs.two_le
    omega
  have ht1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by
    have := ht.two_le
    omega
  have hple : (1 : ℕ) ≤ p * q * r * s * t := by
    have h1 : 2 * 2 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    have h2 : 2 * 2 * 2 ≤ p * q * r := Nat.mul_le_mul h1 hr.two_le
    have h3 : 2 * 2 * 2 * 2 ≤ p * q * r * s := Nat.mul_le_mul h2 hs.two_le
    have h4 : 2 * 2 * 2 * 2 * 2 ≤ p * q * r * s * t := Nat.mul_le_mul h3 ht.two_le
    omega
  have hpqrst : ((p * q * r * s * t : ℕ) : ℤ) =
      (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) * (t : ℤ) := by
    push_cast
    ring
  have h1 : ((2 * ((p - 1) * (q - 1) * (r - 1) * (s - 1) * (t - 1)) : ℕ) : ℤ)
      = ((p * q * r * s * t - 1 : ℕ) : ℤ) := by
    exact_mod_cast h
  rw [Nat.cast_sub hple, hpqrst] at h1
  push_cast at h1
  rw [hp1, hq1, hr1, hs1, ht1] at h1
  nlinarith [h1]

/-- The five-factor identity forces the coefficient of `s` to be positive. -/
theorem lehmer_five_positive_coefficient {p q r s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (h : 2 * ((p - 1) * (q - 1) * (r - 1) * (s - 1) * (t - 1))
      = p * q * r * s * t - 1) :
    0 < 2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) -
      (p : ℤ) * (q : ℤ) * (r : ℤ) := by
  have hkey := lehmer_five_key hp hq hr hs ht h
  have hP4 : (1 : ℤ) < (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) := by
    have h1 : 2 * 2 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    have h2 : 2 * 2 * 2 ≤ p * q * r := Nat.mul_le_mul h1 hr.two_le
    have h3 : 2 * 2 * 2 * 2 ≤ p * q * r * s := Nat.mul_le_mul h2 hs.two_le
    exact_mod_cast (show 1 < p * q * r * s by omega)
  have ht1 : (1 : ℤ) < (t : ℤ) := by
    have ht2 := ht.two_le
    exact_mod_cast (show 1 < t by omega)
  let C : ℤ := 2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) -
    (p : ℤ) * (q : ℤ) * (r : ℤ)
  have hDpos : 0 <
      2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) -
        (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) := by
    by_contra hD
    have hD' :
        2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) -
          (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) ≤ 0 := by omega
    have hmul : ((t : ℤ) - 1) *
        (2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) -
          (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) hD'
    nlinarith [hkey]
  have hDform :
      2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) -
          (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)
        = ((s : ℤ) - 1) * C - (p : ℤ) * (q : ℤ) * (r : ℤ) := by
    dsimp [C]
    ring
  have hP3 : (0 : ℤ) < (p : ℤ) * (q : ℤ) * (r : ℤ) := by
    have hpq : 0 < (p : ℤ) * (q : ℤ) := mul_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hq.pos)
    exact mul_pos hpq (by exact_mod_cast hr.pos)
  rw [hDform] at hDpos
  have hs1 : (0 : ℤ) ≤ (s : ℤ) - 1 := by
    have hs2 : 1 ≤ s := by have := hs.two_le; omega
    have hs2z : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs2
    linarith
  by_contra hC
  have hC' : C ≤ 0 := by omega
  have hmul : ((s : ℤ) - 1) * C ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs1 hC'
  nlinarith [hDpos, hP3, hmul]

/-- Ordering the last three primes gives a sharp upper bound for the same coefficient. -/
theorem lehmer_five_coefficient_bound {p q r s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hrs : r < s) (hst : s < t)
    (h : 2 * ((p - 1) * (q - 1) * (r - 1) * (s - 1) * (t - 1))
      = p * q * r * s * t - 1) :
    2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) -
      (p : ℤ) * (q : ℤ) * (r : ℤ) < 2 * (p : ℤ) * (q : ℤ) := by
  have hkey := lehmer_five_key hp hq hr hs ht h
  have hCpos := lehmer_five_positive_coefficient hp hq hr hs ht h
  let C : ℤ := 2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) -
    (p : ℤ) * (q : ℤ) * (r : ℤ)
  have hDform :
      2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) -
          (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)
        = ((s : ℤ) - 1) * C - (p : ℤ) * (q : ℤ) * (r : ℤ) := by
    dsimp [C]
    ring
  have hP4 : (1 : ℤ) < (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) := by
    have h1 : 2 * 2 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    have h2 : 2 * 2 * 2 ≤ p * q * r := Nat.mul_le_mul h1 hr.two_le
    have h3 : 2 * 2 * 2 * 2 ≤ p * q * r * s := Nat.mul_le_mul h2 hs.two_le
    exact_mod_cast (show 1 < p * q * r * s by omega)
  have hDpos : 0 <
      2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) -
        (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) := by
    by_contra hD
    have hD' :
        2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) -
          (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) ≤ 0 := by omega
    have hmul : ((t : ℤ) - 1) *
        (2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) -
          (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by have := ht.two_le; omega) hD'
    nlinarith [hkey, hP4]
  have hspos : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hs.pos
  have hstz : (s : ℤ) ≤ (t : ℤ) - 1 := by
    have hst' : s + 1 ≤ t := by omega
    have hstz' : (s : ℤ) + 1 ≤ (t : ℤ) := by exact_mod_cast hst'
    linarith
  have hscale : ((s : ℤ) - 1) * C < 2 * (p : ℤ) * (q : ℤ) * (r : ℤ) := by
    have hmul := mul_le_mul_of_nonneg_right hstz (le_of_lt hDpos)
    rw [hkey, hDform] at hmul
    have hpqr : (0 : ℤ) < (p : ℤ) * (q : ℤ) * (r : ℤ) := by
      have hpq : (0 : ℤ) < (p : ℤ) * (q : ℤ) := mul_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hq.pos)
      exact mul_pos hpq (by exact_mod_cast hr.pos)
    nlinarith [hmul, hpqr]
  have hsminus : (0 : ℤ) ≤ (s : ℤ) - 1 := by linarith
  have hrle : (r : ℤ) ≤ (s : ℤ) - 1 := by
    have hrs' : r + 1 ≤ s := by omega
    have hrsz : (r : ℤ) + 1 ≤ (s : ℤ) := by exact_mod_cast hrs'
    linarith
  have hpqpos : (0 : ℤ) < 2 * (p : ℤ) * (q : ℤ) := by
    have hpq : (0 : ℤ) < (p : ℤ) * (q : ℤ) := mul_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hq.pos)
    nlinarith
  by_contra hbound
  have hbound' : 2 * (p : ℤ) * (q : ℤ) ≤ C := by omega
  have hmul₁ := mul_le_mul_of_nonneg_left hbound' hsminus
  have hmul₂ := mul_le_mul_of_nonneg_left hrle (le_of_lt hpqpos)
  nlinarith [hscale, hmul₁, hmul₂]

/-- In increasing order, the least prime in a five-factor solution must be three. -/
theorem lehmer_five_smallest_prime_eq_three {p q r s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hpge : 3 ≤ p)
    (h : 2 * ((p - 1) * (q - 1) * (r - 1) * (s - 1) * (t - 1))
      = p * q * r * s * t - 1) : p = 3 := by
  by_contra hp3
  have hp5 : 5 ≤ p := by
    have hp4 : p ≠ 4 := by
      intro heq
      subst p
      norm_num at hp
    omega
  have hq7 : 7 ≤ q := by
    have hq6 : 6 ≤ q := by omega
    by_contra hq7
    have hqeq : q = 6 := by omega
    subst q
    norm_num at hq
  have hr11 : 11 ≤ r := by
    have hr8 : 8 ≤ r := by omega
    by_contra hr11
    have hrle : r ≤ 10 := by omega
    interval_cases r <;> norm_num at hr
  have hbound := lehmer_five_coefficient_bound hp hq hr hs ht hrs hst h
  have hpz : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
  have hqz : (7 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq7
  have hrz : (11 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr11
  have hA : (0 : ℤ) ≤ ((q : ℤ) - 7) * ((r : ℤ) - 4) + 5 * (r : ℤ) - 26 := by
    have hmul : (0 : ℤ) ≤ ((q : ℤ) - 7) * ((r : ℤ) - 4) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hB : (0 : ℤ) ≤ ((q : ℤ) - 7) * (3 * (r : ℤ) - 18) :=
    mul_nonneg (by linarith) (by linarith)
  have hC : (0 : ℤ) ≤ ((r : ℤ) - 11) * 13 :=
    mul_nonneg (by linarith) (by norm_num)
  let F : ℤ := 2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) -
    (p : ℤ) * (q : ℤ) * (r : ℤ) - 2 * (p : ℤ) * (q : ℤ)
  have hFid : F = 25 + ((p : ℤ) - 5) *
      (((q : ℤ) - 7) * ((r : ℤ) - 4) + 5 * (r : ℤ) - 26) +
      ((q : ℤ) - 7) * (3 * (r : ℤ) - 18) + ((r : ℤ) - 11) * 13 := by
    dsimp [F]
    ring
  have hF : 0 < F := by
    rw [hFid]
    have hpterm : (0 : ℤ) ≤ ((p : ℤ) - 5) *
        (((q : ℤ) - 7) * ((r : ℤ) - 4) + 5 * (r : ℤ) - 26) :=
      mul_nonneg (by linarith) hA
    linarith
  dsimp [F] at hF
  have hcontra :
      2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) -
        (p : ℤ) * (q : ℤ) * (r : ℤ) < 2 * (p : ℤ) * (q : ℤ) := hbound
  linarith

/-- If the least prime is three, the next prime is at most eleven. -/
theorem lehmer_five_second_prime_le_eleven {p q r s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hp3 : p = 3)
    (h : 2 * ((p - 1) * (q - 1) * (r - 1) * (s - 1) * (t - 1))
      = p * q * r * s * t - 1) : q ≤ 11 := by
  subst p
  by_contra hqle
  have hq13 : 13 ≤ q := by
    have hq12 : q ≠ 12 := by intro heq; subst q; norm_num at hq
    omega
  have hbound := lehmer_five_coefficient_bound hp hq hr hs ht hrs hst h
  have hformula :
      2 * ((3 : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) -
          (3 : ℤ) * (q : ℤ) * (r : ℤ)
        = ((q : ℤ) - 4) * ((r : ℤ) - 4) - 12 := by ring
  have hbound' : ((q : ℤ) - 4) * ((r : ℤ) - 4) < 6 * (q : ℤ) + 12 := by
    have hqbound :
        2 * ((3 : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) -
          (3 : ℤ) * (q : ℤ) * (r : ℤ) < 6 * (q : ℤ) := by
      simpa using hbound
    rw [hformula] at hqbound
    linarith
  have hqz : (13 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq13
  have hqminus : (0 : ℤ) ≤ (q : ℤ) - 4 := by linarith
  have hrminus : (q : ℤ) - 3 ≤ (r : ℤ) - 4 := by
    have hqr' : q + 1 ≤ r := by omega
    have hqr'z : (q : ℤ) + 1 ≤ (r : ℤ) := by exact_mod_cast hqr'
    linarith
  have hmul : ((q : ℤ) - 4) * ((q : ℤ) - 3) ≤
      ((q : ℤ) - 4) * ((r : ℤ) - 4) :=
    mul_le_mul_of_nonneg_left hrminus hqminus
  have hqprod : (0 : ℤ) ≤ ((q : ℤ) - 13) * (q : ℤ) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [hbound', hmul, hqprod]

/-- A general bound for the penultimate factor, with only integer arithmetic. -/
lemma lehmer_tail_bound {P C s t : ℤ} (hP : 1 < P) (hs : 1 < s)
    (ht : 1 < t) (hst : s < t)
    (h : (t - 1) * ((s - 1) * C - P) = P * s - 1) :
    0 < (s - 1) * C - P ∧ (s - 1) * C < 2 * P := by
  have hD : 0 < (s - 1) * C - P := by
    by_contra hn
    have hmul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t - 1 by omega)
      (show (s - 1) * C - P ≤ 0 by omega)
    nlinarith [h, hmul]
  refine ⟨hD, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right (show s ≤ t - 1 by omega) (le_of_lt hD)
  rw [h] at hmul
  nlinarith [hmul]

/-- Five distinct primes in increasing order cannot satisfy the Lehmer equation. -/
theorem lehmer_five_ordered {p q r s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t) :
    2 * ((p - 1) * (q - 1) * (r - 1) * (s - 1) * (t - 1)) ≠
      p * q * r * s * t - 1 := by
  intro h
  have hp2 : p ≠ 2 := by
    intro heq
    have hpos : 0 < p * q * r * s * t := by
      have := hp.pos; have := hq.pos; have := hr.pos; have := hs.pos; have := ht.pos
      positivity
    have hdiv : 2 ∣ p * q * r * s * t := by
      rw [heq]
      exact ⟨q * r * s * t, by ring⟩
    obtain ⟨c, hc⟩ := hdiv
    omega
  have hpge : 3 ≤ p := by have := hp.two_le; omega
  have hp3 := lehmer_five_smallest_prime_eq_three hp hq hr hs ht hpq hqr hrs hst hpge h
  have hqle := lehmer_five_second_prime_le_eleven hp hq hr hs ht hpq hqr hrs hst hp3 h
  have hCpos := lehmer_five_positive_coefficient hp hq hr hs ht h
  have hCbound := lehmer_five_coefficient_bound hp hq hr hs ht hrs hst h
  have hkey := lehmer_five_key hp hq hr hs ht h
  have hP : (1 : ℤ) < (p : ℤ) * (q : ℤ) * (r : ℤ) := by
    have h1 : 2 * 2 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    have h2 : 2 * 2 * 2 ≤ p * q * r := Nat.mul_le_mul h1 hr.two_le
    exact_mod_cast (show 1 < p * q * r by omega)
  have hsz : (1 : ℤ) < (s : ℤ) := by have := hs.two_le; omega
  have htz : (1 : ℤ) < (t : ℤ) := by have := ht.two_le; omega
  have hstz : (s : ℤ) < (t : ℤ) := by exact_mod_cast hst
  have hkey' : ((t : ℤ) - 1) *
      (((s : ℤ) - 1) *
        (2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) -
          (p : ℤ) * (q : ℤ) * (r : ℤ)) - (p : ℤ) * (q : ℤ) * (r : ℤ)) =
      ((p : ℤ) * (q : ℤ) * (r : ℤ)) * (s : ℤ) - 1 := by
    nlinarith only [hkey]
  have htail := lehmer_tail_bound hP hsz htz hstz hkey'
  subst p
  have hqcases : q = 5 ∨ q = 7 ∨ q = 11 := by
    interval_cases q <;> first | (norm_num at hq; done) | norm_num
  rcases hqcases with rfl | rfl | rfl
  all_goals
    norm_num at hCpos hCbound
    have hrle : r ≤ 45 := by omega
    interval_cases r <;> norm_num at hr
  all_goals try omega
  all_goals
    norm_num at htail hkey'
    have hsle : s ≤ 510 := by omega
    interval_cases s <;> norm_num at hs
  all_goals
    try omega
  have htval : t = 65535 := by omega
  subst t
  norm_num at ht

/-- Euler-totient form of the ordered five-prime result. -/
theorem totient_five_ordered_ne {p q r s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t) :
    2 * (p * q * r * s * t).totient ≠ p * q * r * s * t - 1 := by
  have cop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → Nat.Coprime a b := by
    intro a b ha hb hab
    exact (Nat.coprime_primes ha hb).mpr (by omega)
  have hcop1 : Nat.Coprime p q := cop p q hp hq hpq
  have hcop2 : Nat.Coprime (p * q) r :=
    (cop p r hp hr (by omega)).mul_left (cop q r hq hr hqr)
  have hcop3 : Nat.Coprime (p * q * r) s :=
    ((cop p s hp hs (by omega)).mul_left (cop q s hq hs (by omega))).mul_left
      (cop r s hr hs hrs)
  have hcop4 : Nat.Coprime (p * q * r * s) t :=
    (((cop p t hp ht (by omega)).mul_left (cop q t hq ht (by omega))).mul_left
      (cop r t hr ht (by omega))).mul_left (cop s t hs ht hst)
  rw [Nat.totient_mul hcop4, Nat.totient_mul hcop3, Nat.totient_mul hcop2,
    Nat.totient_mul hcop1, Nat.totient_prime hp, Nat.totient_prime hq,
    Nat.totient_prime hr, Nat.totient_prime hs, Nat.totient_prime ht]
  exact lehmer_five_ordered hp hq hr hs ht hpq hqr hrs hst

/-- Extract the increasing prime factorization of a squarefree number with five prime factors. -/
theorem squarefree_five_prime_factors_ordered {m : ℕ} (hm : Squarefree m)
    (hcard : m.primeFactors.card = 5) :
    ∃ p q r s t : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ t.Prime ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ m = p * q * r * s * t := by
  have hnodup := hm.nodup_primeFactorsList
  have hlen : m.primeFactorsList.length = 5 := by
    rw [← List.toFinset_card_of_nodup hnodup, Nat.toFinset_factors]
    exact hcard
  obtain ⟨p, l₁, he₁, hl₁⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨q, l₂, he₂, hl₂⟩ := List.length_eq_succ_iff.mp hl₁
  obtain ⟨r, l₃, he₃, hl₃⟩ := List.length_eq_succ_iff.mp hl₂
  obtain ⟨s, l₄, he₄, hl₄⟩ := List.length_eq_succ_iff.mp hl₃
  obtain ⟨t, l₅, he₅, hl₅⟩ := List.length_eq_succ_iff.mp hl₄
  have hnil : l₅ = [] := List.length_eq_zero_iff.mp hl₅
  have hlist : m.primeFactorsList = [p, q, r, s, t] := by
    rw [← he₁, ← he₂, ← he₃, ← he₄, ← he₅, hnil]
  have hprimes : ∀ a ∈ [p, q, r, s, t], Nat.Prime a := by
    intro a ha
    apply Nat.prime_of_mem_primeFactorsList
    rwa [hlist]
  have horder := ((Nat.primeFactorsList_sorted m).sortedLT_of_nodup hnodup).pairwise
  rw [hlist] at horder
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at horder
  refine ⟨p, q, r, s, t, hprimes p (by simp), hprimes q (by simp),
    hprimes r (by simp), hprimes s (by simp), hprimes t (by simp),
    horder.1.1, horder.2.1.1, horder.2.2.1.1, horder.2.2.2.1, ?_⟩
  have hprod := Nat.prod_primeFactorsList hm.ne_zero
  rw [hlist] at hprod
  simpa only [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hprod.symm

/-- The five-prime result without any chosen order or explicit prime factorization. -/
theorem totient_ne_half_pred_of_squarefree_five {m : ℕ} (hm : Squarefree m)
    (hcard : m.primeFactors.card = 5) : 2 * m.totient ≠ m - 1 := by
  obtain ⟨p, q, r, s, t, hp, hq, hr, hs, ht, hpq, hqr, hrs, hst, heq⟩ :=
    squarefree_five_prime_factors_ordered hm hcard
  rw [heq]
  exact totient_five_ordered_ne hp hq hr hs ht hpq hqr hrs hst

/-- A positive solution of the factor-two Lehmer equation is necessarily squarefree. -/
theorem squarefree_of_two_mul_totient_eq {m : ℕ} (hm : m ≠ 0)
    (heq : 2 * m.totient = m - 1) : Squarefree m := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hsq
  have hsq' : p ^ 2 ∣ m := by simpa only [pow_two] using hsq
  have hptot : p ∣ m.totient := by
    have hprime : p ∣ (p ^ 2).totient := by
      rw [show (p ^ 2).totient = p * (p - 1) by
        simpa using Nat.totient_prime_pow_succ hp 1]
      exact dvd_mul_right p (p - 1)
    exact hprime.trans (Nat.totient_dvd_of_dvd hsq')
  have hpm : p ∣ m := (dvd_mul_right p p).trans hsq
  have hpred : p ∣ m - 1 := by
    rw [← heq]
    exact dvd_mul_of_dvd_right hptot 2
  have hpone := Nat.dvd_sub hpm hpred
  rw [show m - (m - 1) = 1 by omega] at hpone
  exact hp.not_dvd_one hpone

/-- Five distinct prime divisors exclude the equation even without assuming squarefreeness. -/
theorem totient_five_prime_factors_ne {m : ℕ} (hcard : m.primeFactors.card = 5) :
    2 * m.totient ≠ m - 1 := by
  intro heq
  have hm : m ≠ 0 := by intro hm; subst m; simp at hcard
  exact totient_ne_half_pred_of_squarefree_five (squarefree_of_two_mul_totient_eq hm heq)
    hcard heq

/-- The omega-five special case of the equality conjecture in OEIS A037225. -/
theorem a037225_five_prime_factors (n : ℕ)
    (hcard : (2 * n + 1).primeFactors.card = 5) : (2 * n + 1).totient ≠ n := by
  intro heq
  apply totient_five_prime_factors_ne hcard
  omega



/- Source: LehmerSmallOmega.lean -/

/-! Combining the elementary cases: positive solutions have at least six distinct prime factors. -/

/-- Euler-totient form of the existing ordered four-prime theorem. -/
theorem totient_four_ordered_ne {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    2 * (p * q * r * s).totient ≠ p * q * r * s - 1 := by
  have cop : ∀ a b : ℕ, a.Prime → b.Prime → a < b → Nat.Coprime a b := by
    intro a b ha hb hab
    exact (Nat.coprime_primes ha hb).mpr (by omega)
  have hcop1 : Nat.Coprime p q := cop p q hp hq hpq
  have hcop2 : Nat.Coprime (p * q) r :=
    (cop p r hp hr (by omega)).mul_left (cop q r hq hr hqr)
  have hcop3 : Nat.Coprime (p * q * r) s :=
    ((cop p s hp hs (by omega)).mul_left (cop q s hq hs (by omega))).mul_left
      (cop r s hr hs hrs)
  rw [Nat.totient_mul hcop3, Nat.totient_mul hcop2, Nat.totient_mul hcop1,
    Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_prime hr, Nat.totient_prime hs]
  exact lehmer_four_ordered hp hq hr hs hpq hqr hrs

/-- No strictly increasing list of at most five primes supplies a solution. -/
lemma totient_ordered_prime_list_ne (l : List ℕ)
    (hp : ∀ p ∈ l, Nat.Prime p) (ho : l.Pairwise (· < ·)) (hlen : l.length ≤ 5) :
    2 * l.prod.totient ≠ l.prod - 1 := by
  rcases l with _ | ⟨p, l⟩
  · norm_num
  rcases l with _ | ⟨q, l⟩
  · have hpp := hp p (by simp)
    simp only [List.prod_cons, List.prod_nil, mul_one]
    rw [Nat.totient_prime hpp]
    have := hpp.two_le
    omega
  rcases l with _ | ⟨r, l⟩
  · have hpp := hp p (by simp)
    have hqq := hp q (by simp)
    have hpq : p < q := (List.pairwise_cons.mp ho).1 q (by simp)
    simpa using two_mul_totient_mul_ne_sub_one hpp hqq (by omega)
  rcases l with _ | ⟨s, l⟩
  · have hpp := hp p (by simp)
    have hqq := hp q (by simp)
    have hrr := hp r (by simp)
    have hpq : p < q := (List.pairwise_cons.mp ho).1 q (by simp)
    have hpr : p < r := (List.pairwise_cons.mp ho).1 r (by simp)
    have hqr : q < r := (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).1 r (by simp)
    simpa [mul_assoc] using totient_three_primes_ne hpp hqq hrr
      (by omega) (by omega) (by omega)
  rcases l with _ | ⟨t, l⟩
  · have hpp := hp p (by simp)
    have hqq := hp q (by simp)
    have hrr := hp r (by simp)
    have hss := hp s (by simp)
    have hoq := (List.pairwise_cons.mp ho).2
    have hor := (List.pairwise_cons.mp hoq).2
    have hpq : p < q := (List.pairwise_cons.mp ho).1 q (by simp)
    have hqr : q < r := (List.pairwise_cons.mp hoq).1 r (by simp)
    have hrs : r < s := (List.pairwise_cons.mp hor).1 s (by simp)
    simpa [mul_assoc] using totient_four_ordered_ne hpp hqq hrr hss hpq hqr hrs
  have hnil : l = [] := by
    have hzero : l.length = 0 := by simp only [List.length_cons] at hlen; omega
    exact List.length_eq_zero_iff.mp hzero
  subst l
  have hpp := hp p (by simp)
  have hqq := hp q (by simp)
  have hrr := hp r (by simp)
  have hss := hp s (by simp)
  have htt := hp t (by simp)
  have hoq := (List.pairwise_cons.mp ho).2
  have hor := (List.pairwise_cons.mp hoq).2
  have hos := (List.pairwise_cons.mp hor).2
  have hpq : p < q := (List.pairwise_cons.mp ho).1 q (by simp)
  have hqr : q < r := (List.pairwise_cons.mp hoq).1 r (by simp)
  have hrs : r < s := (List.pairwise_cons.mp hor).1 s (by simp)
  have hst : s < t := (List.pairwise_cons.mp hos).1 t (by simp)
  simpa [mul_assoc] using totient_five_ordered_ne hpp hqq hrr hss htt hpq hqr hrs hst

/-- A squarefree number with at most five distinct prime factors is not a solution. -/
theorem totient_ne_of_squarefree_small_omega {m : ℕ} (hm : Squarefree m)
    (hcard : m.primeFactors.card ≤ 5) : 2 * m.totient ≠ m - 1 := by
  have hnodup := hm.nodup_primeFactorsList
  have hlen : m.primeFactorsList.length ≤ 5 := by
    rw [← List.toFinset_card_of_nodup hnodup, Nat.toFinset_factors]
    exact hcard
  have hprimes : ∀ p ∈ m.primeFactorsList, Nat.Prime p := by
    intro p hp
    exact Nat.prime_of_mem_primeFactorsList hp
  have horder := ((Nat.primeFactorsList_sorted m).sortedLT_of_nodup hnodup).pairwise
  have hne := totient_ordered_prime_list_ne m.primeFactorsList hprimes horder hlen
  rwa [Nat.prod_primeFactorsList hm.ne_zero] at hne

/-- The cumulative omega-at-most-five exclusion, without any squarefree or parity assumption. -/
theorem totient_ne_of_small_omega {m : ℕ} (hm : 0 < m)
    (hcard : m.primeFactors.card ≤ 5) : 2 * m.totient ≠ m - 1 := by
  intro heq
  exact totient_ne_of_squarefree_small_omega
    (squarefree_of_two_mul_totient_eq (by omega) heq) hcard heq

/-- Every positive solution has at least six distinct prime divisors. -/
theorem six_le_prime_factors_card_of_two_totient_eq {m : ℕ} (hm : 0 < m)
    (heq : 2 * m.totient = m - 1) : 6 ≤ m.primeFactors.card := by
  by_contra hcard
  exact totient_ne_of_small_omega hm (by omega) heq

/-- The omega-at-most-five equality case of OEIS A037225. -/
theorem a037225_small_omega (n : ℕ) (hcard : (2 * n + 1).primeFactors.card ≤ 5) :
    (2 * n + 1).totient ≠ n := by
  intro heq
  apply totient_ne_of_small_omega (by omega : 0 < 2 * n + 1) hcard
  omega


/- Source: KPhiSmallOmega.lean -/

/-! A uniform product bound upgrades the quotient-two result to every quotient k >= 2. -/

namespace LehmerK

/-- Componentwise comparison with the first five odd primes, using only natural arithmetic. -/
lemma five_factor_bound {p q r s t : ℕ}
    (hp : 3 ≤ p) (hq : 5 ≤ q) (hr : 7 ≤ r) (hs : 11 ≤ s) (ht : 13 ≤ t) :
    384 * (p * q * r * s * t) ≤
      1001 * ((p - 1) * (q - 1) * (r - 1) * (s - 1) * (t - 1)) := by
  have hp' : 2 * p ≤ 3 * (p - 1) := by omega
  have hq' : 4 * q ≤ 5 * (q - 1) := by omega
  have hr' : 6 * r ≤ 7 * (r - 1) := by omega
  have hs' : 10 * s ≤ 11 * (s - 1) := by omega
  have ht' : 12 * t ≤ 13 * (t - 1) := by omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp' hq') hr') hs') ht'
  have hw : 5760 * (p * q * r * s * t) ≤
      15015 * ((p - 1) * (q - 1) * (r - 1) * (s - 1) * (t - 1)) := by
    convert h using 1 <;> ring
  omega

/-- The same bound holds for a shorter sorted list of distinct odd primes. -/
lemma odd_prime_list_bound (l : List ℕ) (hp : ∀ p ∈ l, Nat.Prime p)
    (hodd : ∀ p ∈ l, p % 2 = 1) (ho : l.Pairwise (· < ·)) (hlen : l.length ≤ 5) :
    384 * l.prod ≤ 1001 * (l.map (fun p => p - 1)).prod := by
  rcases l with _ | ⟨p, l⟩
  · norm_num
  have hpp := hp p (by simp)
  have hpodd := hodd p (by simp)
  have hp3 : 3 ≤ p := by have := hpp.two_le; omega
  rcases l with _ | ⟨q, l⟩
  · simp only [List.prod_cons, List.prod_nil, List.map_cons, List.map_nil, mul_one]
    omega
  have hqq := hp q (by simp)
  have hqodd := hodd q (by simp)
  have hpq : p < q := (List.pairwise_cons.mp ho).1 q (by simp)
  have hq5 : 5 ≤ q := by omega
  have hoq := (List.pairwise_cons.mp ho).2
  rcases l with _ | ⟨r, l⟩
  · have hb := five_factor_bound hp3 hq5 (by decide : 7 ≤ 7)
      (by decide : 11 ≤ 11) (by decide : 13 ≤ 13)
    simp only [List.prod_cons, List.prod_nil, List.map_cons, List.map_nil, mul_one]
    nlinarith only [hb, Nat.zero_le ((p - 1) * (q - 1))]
  have hrr := hp r (by simp)
  have hrodd := hodd r (by simp)
  have hqr : q < r := (List.pairwise_cons.mp hoq).1 r (by simp)
  have hr7 : 7 ≤ r := by omega
  have hor := (List.pairwise_cons.mp hoq).2
  rcases l with _ | ⟨s, l⟩
  · have hb := five_factor_bound hp3 hq5 hr7
      (by decide : 11 ≤ 11) (by decide : 13 ≤ 13)
    simp only [List.prod_cons, List.prod_nil, List.map_cons, List.map_nil, mul_one]
    nlinarith only [hb, Nat.zero_le ((p - 1) * (q - 1) * (r - 1))]
  have hss := hp s (by simp)
  have hsodd := hodd s (by simp)
  have hrs : r < s := (List.pairwise_cons.mp hor).1 s (by simp)
  have hs9 : s ≠ 9 := by intro heq; subst s; norm_num at hss
  have hs11 : 11 ≤ s := by omega
  have hos := (List.pairwise_cons.mp hor).2
  rcases l with _ | ⟨t, l⟩
  · have hb := five_factor_bound hp3 hq5 hr7 hs11 (by decide : 13 ≤ 13)
    simp only [List.prod_cons, List.prod_nil, List.map_cons, List.map_nil, mul_one]
    nlinarith only [hb, Nat.zero_le ((p - 1) * (q - 1) * (r - 1) * (s - 1))]
  have htodd := hodd t (by simp)
  have hst : s < t := (List.pairwise_cons.mp hos).1 t (by simp)
  have ht13 : 13 ≤ t := by omega
  have hnil : l = [] := by
    have hzero : l.length = 0 := by simp only [List.length_cons] at hlen; omega
    exact List.length_eq_zero_iff.mp hzero
  subst l
  simpa [mul_assoc] using five_factor_bound hp3 hq5 hr7 hs11 ht13

/-- Euler's product formula transfers the bound from the radical to any odd natural number. -/
theorem totient_lower_bound {n : ℕ} (hn : Odd n) (hcard : n.primeFactors.card ≤ 5) :
    384 * n ≤ 1001 * n.totient := by
  let l := n.primeFactors.sort
  have hprime : ∀ p ∈ l, Nat.Prime p := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (by simpa [l] using hp)
  have hodd : ∀ p ∈ l, p % 2 = 1 := by
    intro p hp
    have hpm : p ∣ n := Nat.dvd_of_mem_primeFactors (by simpa [l] using hp)
    rcases (hprime p hp).eq_two_or_odd' with heq | ho
    · subst p
      obtain ⟨d, hd⟩ := hpm
      have hno := Nat.odd_iff.mp hn
      omega
    · exact Nat.odd_iff.mp ho
  have hlen : l.length ≤ 5 := by simpa [l] using hcard
  have horder : l.Pairwise (· < ·) := n.primeFactors.sortedLT_sort.pairwise
  have hbound := odd_prime_list_bound l hprime hodd horder hlen
  have hprod : l.prod = ∏ p ∈ n.primeFactors, p := by
    have h := List.prod_toFinset id (n.primeFactors.sort_nodup (· ≤ ·))
    simpa [l] using h.symm
  have hpred : (l.map (fun p => p - 1)).prod = ∏ p ∈ n.primeFactors, (p - 1) := by
    have h := List.prod_toFinset (fun p : ℕ => p - 1) (n.primeFactors.sort_nodup (· ≤ ·))
    simpa [l] using h.symm
  rw [hprod, hpred] at hbound
  have hradpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos (fun p hp => Nat.pos_of_mem_primeFactors hp)
  have heuler := Nat.totient_mul_prod_primeFactors n
  have hscaled : (384 * n) * (∏ p ∈ n.primeFactors, p) ≤
      (1001 * n.totient) * (∏ p ∈ n.primeFactors, p) := by
    calc
      (384 * n) * (∏ p ∈ n.primeFactors, p) = n * (384 * (∏ p ∈ n.primeFactors, p)) := by ring
      _ ≤ n * (1001 * (∏ p ∈ n.primeFactors, (p - 1))) := Nat.mul_le_mul_left n hbound
      _ = 1001 * (n * (∏ p ∈ n.primeFactors, (p - 1))) := by ring
      _ = (1001 * n.totient) * (∏ p ∈ n.primeFactors, p) := by rw [← heuler]; ring
  exact le_of_mul_le_mul_right hscaled hradpos

/-- The parity argument does not need any assumption on the quotient. -/
lemma odd_of_solution {n k : ℕ} (hn : 2 < n) (h : k * n.totient = n - 1) : Odd n := by
  have hdiv : 2 ∣ n - 1 := by
    rw [← h]
    exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Nat.totient_even hn)) k
  obtain ⟨d, hd⟩ := hdiv
  exact Nat.odd_iff.mpr (by omega)

/-- With at most five distinct prime divisors, an odd solution's quotient is below three. -/
theorem quotient_le_two {n k : ℕ} (hn : 0 < n) (hodd : Odd n)
    (hcard : n.primeFactors.card ≤ 5) (h : k * n.totient = n - 1) : k ≤ 2 := by
  have hb := totient_lower_bound hodd hcard
  by_contra hk
  have hk3 : 3 ≤ k := by omega
  have hthree : 3 * n.totient ≤ n - 1 := by
    calc
      3 * n.totient ≤ k * n.totient := Nat.mul_le_mul_right _ hk3
      _ = n - 1 := h
  omega

/-- Uniform exclusion for every quotient k >= 2 and at most five distinct prime factors. -/
theorem k_totient_ne_of_small_omega {n k : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (hcard : n.primeFactors.card ≤ 5) : k * n.totient ≠ n - 1 := by
  intro h
  have hn3 : 2 < n := by
    by_contra hn3
    have hnle : n ≤ 2 := by omega
    interval_cases n <;> norm_num at h <;> omega
  have hk2 := quotient_le_two hn (odd_of_solution hn3 h) hcard h
  have hkeq : k = 2 := by omega
  subst k
  exact totient_ne_of_small_omega hn hcard h

/-- The small-omega part of Lehmer's divisibility problem for composite numbers. -/
theorem totient_not_dvd_pred {n : ℕ} (hn : 1 < n) (hcomposite : ¬ n.Prime)
    (hcard : n.primeFactors.card ≤ 5) : ¬ n.totient ∣ n - 1 := by
  rintro ⟨k, hk⟩
  have hk0 : k ≠ 0 := by intro heq; subst k; simp at hk; omega
  have hk1 : k ≠ 1 := by
    intro heq
    subst k
    have hphi : n.totient = n - 1 := by simpa using hk.symm
    exact hcomposite ((Nat.totient_eq_iff_prime (by omega)).mp hphi)
  apply k_totient_ne_of_small_omega (by omega : 2 ≤ k) (by omega : 0 < n) hcard
  simpa [mul_comm] using hk.symm

/-- Any positive solution with quotient at least two has at least six distinct prime divisors. -/
theorem six_le_prime_factors_card {n k : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (h : k * n.totient = n - 1) : 6 ≤ n.primeFactors.card := by
  by_contra hcard
  exact k_totient_ne_of_small_omega hk hn (by omega) h

/-- Both assertions of A037225, restricted to at most five distinct prime divisors. -/
theorem a037225_small_omega (n : ℕ) (hcard : (2 * n + 1).primeFactors.card ≤ 5) :
    ((∃ d : ℕ, d ∣ 2 * n + 1 ∧ 1 < d ∧ d < 2 * n + 1) →
      ¬ (2 * n + 1).totient ∣ 2 * n) ∧ (2 * n + 1).totient ≠ n := by
  constructor
  · rintro ⟨d, hd, hd1, hdn⟩ hdiv
    have hnotprime : ¬ Nat.Prime (2 * n + 1) := by
      intro hp
      rcases (Nat.dvd_prime hp).mp hd with heq | heq <;> omega
    apply totient_not_dvd_pred (by omega : 1 < 2 * n + 1) hnotprime hcard
    simpa using hdiv
  · intro heq
    apply k_totient_ne_of_small_omega (by decide : 2 ≤ 2) (by omega : 0 < 2 * n + 1) hcard
    omega

end LehmerK

