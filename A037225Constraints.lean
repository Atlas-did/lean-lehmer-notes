import OmegaSeven

/-! Constraints on counterexamples to the two A037225 conjectures. -/

set_option maxHeartbeats 2000000

namespace LehmerA037225

/-- Any composite solution of Lehmer's divisibility problem has at least seven
distinct prime factors. -/
theorem omega_ge_seven_of_dvd {m : ℕ} (hm : 1 < m) (hcomp : ¬ m.Prime)
    (h : m.totient ∣ m - 1) : 7 ≤ m.primeFactors.card := by
  obtain ⟨k, hk⟩ := h
  have hk0 : k ≠ 0 := by
    intro e
    subst e
    simp at hk
    omega
  have hk1 : k ≠ 1 := by
    intro e
    subst e
    have hphi : m.totient = m - 1 := by simpa using hk.symm
    exact hcomp ((Nat.totient_eq_iff_prime (by omega)).mp hphi)
  have hk2 : 2 ≤ k := by omega
  have heq : k * m.totient = m - 1 := by
    rw [mul_comm]
    exact hk.symm
  exact LehmerSeven.seven_le_omega (by omega) hk2 heq

/-- A counterexample to the second A037225 conjecture is squarefree, odd,
not divisible by 3, congruent to 1 mod 4, and has at least seven prime factors. -/
theorem h4_counterexample_constraints {m : ℕ} (hm : 1 < m) (h4 : m % 4 = 1)
    (h : 2 * m.totient = m - 1) :
    Squarefree m ∧ Odd m ∧ ¬ 3 ∣ m ∧ 7 ≤ m.primeFactors.card := by
  have hm2 : 2 < m := by
    by_contra hle
    have hm2' : m = 2 := by omega
    subst hm2'
    norm_num at h4
  have hn0 : 0 < m := by omega
  refine ⟨squarefree_of_k_totient_eq (by decide : 1 ≤ 2) hn0 h,
    odd_of_k_totient_eq (by decide : 2 ≤ 2) hm2 h, ?_,
    LehmerSeven.seven_le_omega hn0 (by decide : 2 ≤ 2) h⟩
  intro h3
  exact LehmerObstructions.two_totient_ne_of_three_dvd hn0 h3 h

lemma two_dvd_pred_of_odd {p : ℕ} (hp : Odd p) : 2 ∣ p - 1 := by
  obtain ⟨k, hk⟩ := hp
  exact ⟨k, by omega⟩

lemma pow_two_dvd_prod {S : Finset ℕ} (h : ∀ p ∈ S, 2 ∣ p - 1) :
    2 ^ S.card ∣ ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : 2 ∣ a - 1 := h a (Finset.mem_insert_self a s)
      have h2 : 2 ^ s.card ∣ ∏ p ∈ s, (p - 1) :=
        ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
      have hpow : 2 ^ (s.card + 1) = 2 * 2 ^ s.card := by
        rw [pow_succ]
        ring
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, hpow]
      exact Nat.mul_dvd_mul h1 h2

/-- For a solution of 2 phi(n) = n - 1, n - 1 is divisible by 2^(omega(n)+1). -/
lemma pow_two_dvd_pred {n : ℕ} (hn : 0 < n) (h : 2 * n.totient = n - 1) :
    2 ^ (n.primeFactors.card + 1) ∣ n - 1 := by
  have hn2 : 2 < n := by
    by_contra hle
    push_neg at hle
    interval_cases n <;> norm_num at h
  have hodd : Odd n := odd_of_k_totient_eq (by decide : 2 ≤ 2) hn2 h
  have hsf : Squarefree n := squarefree_of_k_totient_eq (by decide : 1 ≤ 2) hn h
  have hphi : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsf,
      Nat.div_self hn, one_mul]
  have h2 : ∀ p ∈ n.primeFactors, 2 ∣ p - 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpne : p ≠ 2 := by
      intro e
      have h2dvd : 2 ∣ n := by
        rw [← e]
        exact Nat.dvd_of_mem_primeFactors hp
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2dvd)
    rcases hpp.eq_two_or_odd' with h2p | hpodd
    · exact absurd h2p hpne
    · exact two_dvd_pred_of_odd hpodd
  have hdvd : 2 ^ n.primeFactors.card ∣ n.totient := by
    rw [hphi]
    exact pow_two_dvd_prod h2
  have hmul : 2 ^ (n.primeFactors.card + 1) ∣ 2 * n.totient := by
    have hpow : 2 ^ (n.primeFactors.card + 1) = 2 * 2 ^ n.primeFactors.card := by
      rw [pow_succ]
      ring
    rw [hpow]
    exact Nat.mul_dvd_mul_left 2 hdvd
  rwa [h] at hmul

/-- A counterexample with at least seven prime factors satisfies 256 | m - 1. -/
lemma h4_mod_256 {m : ℕ} (hm : 1 < m) (h7 : 7 ≤ m.primeFactors.card)
    (h : 2 * m.totient = m - 1) : 256 ∣ m - 1 := by
  have hpow := pow_two_dvd_pred (by omega) h
  have h8 : 8 ≤ m.primeFactors.card + 1 := by omega
  have hdvd : (2 : ℕ) ^ 8 ∣ 2 ^ (m.primeFactors.card + 1) := Nat.pow_dvd_pow 2 h8
  have h256 : (256 : ℕ) = 2 ^ 8 := by norm_num
  rw [h256]
  exact hdvd.trans hpow

end LehmerA037225
