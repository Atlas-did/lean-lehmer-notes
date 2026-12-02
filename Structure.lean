import Mathlib

/-! Structural facts: any n with 2·φ(n) = n − 1 is odd and squarefree. -/

theorem prime_dvd_totient_of_sq_dvd {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h : p ^ 2 ∣ n) :
    p ∣ n.totient := by
  rw [Nat.totient_eq_prod_factorization hn]
  have hk : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp h
  have hmem : p ∈ n.factorization.support := by
    rw [Finsupp.mem_support_iff]
    omega
  have hg : p ∣ p ^ (n.factorization p - 1) * (p - 1) :=
    dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hprod : n.factorization.prod (fun q k => q ^ (k - 1) * (q - 1))
      = ∏ x ∈ n.factorization.support, x ^ (n.factorization x - 1) * (x - 1) := by
    simp [Finsupp.prod]
  rw [hprod]
  exact dvd_trans hg (Finset.dvd_prod_of_mem _ hmem)

theorem squarefree_of_two_totient_eq {n : ℕ} (hn : 0 < n) (h : 2 * n.totient = n - 1) :
    Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hp2
  have hpdvd_n : p ∣ n := by
    obtain ⟨a, ha⟩ := hp2
    exact ⟨a * p, by rw [ha]; ring⟩
  have hp2' : p ^ 2 ∣ n := by rwa [pow_two]
  have hpdvd_phi : p ∣ n.totient := prime_dvd_totient_of_sq_dvd hp (by omega) hp2'
  have hpdvd_rhs : p ∣ n - 1 := by
    rw [← h]
    exact dvd_mul_of_dvd_right hpdvd_phi 2
  have hone : p ∣ 1 := by
    have hsub := Nat.dvd_sub hpdvd_n hpdvd_rhs
    rwa [show n - (n - 1) = 1 by omega] at hsub
  exact hp.not_dvd_one hone

theorem odd_of_two_totient_eq {n : ℕ} (hn : 0 < n) (h : 2 * n.totient = n - 1) : Odd n := by
  by_contra hodd
  have heven : Even n := Nat.not_odd_iff_even.mp hodd
  have h2n : 2 ∣ n := even_iff_two_dvd.mp heven
  have h2lhs : 2 ∣ 2 * n.totient := dvd_mul_right 2 _
  have h2rhs : 2 ∣ n - 1 := by
    rw [← h]
    exact h2lhs
  have hone : 2 ∣ 1 := by
    have hsub := Nat.dvd_sub h2n h2rhs
    rwa [show n - (n - 1) = 1 by omega] at hsub
  omega
