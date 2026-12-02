import Lehmer2
import Lehmer3
import Lehmer4
import Lehmer5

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
