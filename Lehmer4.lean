import Mathlib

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
