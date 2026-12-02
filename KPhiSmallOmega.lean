import LehmerSmallOmega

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
