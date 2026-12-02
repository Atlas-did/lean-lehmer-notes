import KPhi
import KPhiSmallOmega

/-! Structural restrictions with no bound on the number of distinct prime divisors.
These are necessary conditions, not a proof of the unrestricted Lehmer conjecture. -/

namespace LehmerObstructions

theorem prime_pred_dvd_totient {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    p - 1 ∣ n.totient := by
  simpa only [Nat.totient_prime hp] using Nat.totient_dvd_of_dvd hpn

theorem prime_pred_dvd_pred {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (hdiv : n.totient ∣ n - 1) : p - 1 ∣ n - 1 :=
  (prime_pred_dvd_totient hp hpn).trans hdiv

/-- Two prime divisors of a solution cannot satisfy p | q - 1. -/
theorem prime_not_dvd_prime_pred {n p q : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hq : q.Prime) (hpn : p ∣ n) (hqn : q ∣ n)
    (hdiv : n.totient ∣ n - 1) : ¬ p ∣ q - 1 := by
  intro hpq
  have hpred : p ∣ n - 1 := hpq.trans (prime_pred_dvd_pred hq hqn hdiv)
  have hone : p ∣ 1 := by
    have hsub := Nat.dvd_sub hpn hpred
    rwa [show n - (n - 1) = 1 by omega] at hsub
  exact hp.not_dvd_one hone

/-- A valid general restriction: if 3 divides a solution, its quotient is 1 mod 3. -/
theorem quotient_mod_three {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (h : k * n.totient = n - 1) (h3 : 3 ∣ n) : k % 3 = 1 := by
  have hsf := squarefree_of_k_totient_eq (by omega : 1 ≤ k) hn h
  have hdiv : n.totient ∣ n - 1 := ⟨k, by simpa [mul_comm] using h.symm⟩
  have h3prime : Nat.Prime 3 := by decide
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h3prime, h3, by omega⟩
  have hphi : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsf,
      Nat.div_self hn, one_mul]
  have hmod (p : ℕ) (hp : p ∈ n.primeFactors) (hp3 : p ≠ 3) : (p - 1) % 3 = 1 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hp0 : p % 3 ≠ 0 := by
      intro heq
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero heq
      rcases (Nat.dvd_prime hprime).mp h3p with hh | hh <;> omega
    have hp1 : p % 3 ≠ 1 := by
      intro heq
      have hd : 3 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
      exact prime_not_dvd_prime_pred hn h3prime hprime h3 hpn hdiv hd
    have := hprime.two_le
    have := Nat.mod_lt p (by decide : 0 < 3)
    omega
  have hrest : Nat.ModEq 3 (∏ p ∈ n.primeFactors.erase 3, (p - 1)) 1 := by
    apply Nat.ModEq.prod_one
    intro p hp
    exact hmod p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1
  have hsplit : n.totient = 2 * ∏ p ∈ n.primeFactors.erase 3, (p - 1) := by
    rw [hphi, ← Finset.mul_prod_erase n.primeFactors (fun p => p - 1) h3mem]
  have hphi3 : n.totient % 3 = 2 := by
    rw [hsplit, Nat.mul_mod]
    rw [show (∏ p ∈ n.primeFactors.erase 3, (p - 1)) % 3 = 1 from hrest]
  have hn3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
  have heq := congrArg (fun x : ℕ => x % 3) h
  rw [Nat.mul_mod, hphi3] at heq
  have hk3 := Nat.mod_lt k (by decide : 0 < 3)
  have hn1 : (n - 1) % 3 = 2 := by omega
  rw [hn1] at heq
  omega

theorem two_totient_ne_of_three_dvd {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) :
    2 * n.totient ≠ n - 1 := by
  intro h
  have := quotient_mod_three hn (by decide : 2 ≤ 2) h h3
  norm_num at this

theorem four_le_quotient_of_three_dvd {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (h : k * n.totient = n - 1) (h3 : 3 ∣ n) : 4 ≤ k := by
  have := quotient_mod_three hn hk h h3
  omega

theorem two_totient_ne_of_small_omega_or_three_dvd {n : ℕ} (hn : 0 < n)
    (hc : n.primeFactors.card ≤ 5 ∨ 3 ∣ n) : 2 * n.totient ≠ n - 1 := by
  rcases hc with hcard | h3
  · exact LehmerK.k_totient_ne_of_small_omega (by decide) hn hcard
  · exact two_totient_ne_of_three_dvd hn h3

/-- The precise constraints left on any quotient-two counterexample. -/
theorem quotient_two_counterexample_constraints {n : ℕ} (hn : 0 < n)
    (h : 2 * n.totient = n - 1) :
    Squarefree n ∧ Odd n ∧ ¬ 3 ∣ n ∧ 6 ≤ n.primeFactors.card := by
  have hn3 : 2 < n := by
    by_contra hle
    have hnle : n ≤ 2 := by omega
    interval_cases n <;> norm_num at h
  exact ⟨squarefree_of_k_totient_eq (by decide) hn h,
    odd_of_k_totient_eq (by decide) hn3 h,
    fun h3 => two_totient_ne_of_three_dvd hn h3 h,
    LehmerK.six_le_prime_factors_card (by decide) hn h⟩

/-- An infinite subfamily of A037225 H4, without a small-omega hypothesis. -/
theorem a037225_ne_of_three_dvd (n : ℕ) (h3 : 3 ∣ 2 * n + 1) :
    (2 * n + 1).totient ≠ n := by
  intro h
  apply two_totient_ne_of_three_dvd (by omega : 0 < 2 * n + 1) h3
  omega

#print axioms quotient_mod_three
#print axioms two_totient_ne_of_three_dvd
#print axioms a037225_ne_of_three_dvd
#print axioms prime_not_dvd_prime_pred
#print axioms quotient_two_counterexample_constraints

end LehmerObstructions

