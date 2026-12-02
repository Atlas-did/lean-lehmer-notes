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

end LehmerA037225
