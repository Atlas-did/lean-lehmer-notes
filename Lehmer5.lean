import Mathlib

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

