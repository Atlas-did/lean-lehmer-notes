import Mathlib
import Structure
import LehmerObstructions

/-! Toward omega >= 7 for solutions of k * phi(n) = n - 1. -/

set_option maxHeartbeats 2000000

namespace LehmerSeven

/-- For a composite n > 1, the quotient k in k * phi(n) = n - 1 is at least two. -/
theorem two_le_quotient {n k : ℕ} (hn : 1 < n) (hcomp : ¬ n.Prime)
    (h : k * n.totient = n - 1) : 2 ≤ k := by
  by_contra hcon
  push_neg at hcon
  have hk0 : k ≠ 0 := by
    intro e
    subst e
    simp at h
    omega
  have hk1 : k = 1 := by omega
  subst hk1
  have hphi : n.totient = n - 1 := by simpa using h
  exact hcomp ((Nat.totient_eq_iff_prime (by omega)).mp hphi)

lemma ratio6_lt_two :
    (5/4 : ℚ) * (7/6) * (11/10) * (13/12) * (17/16) * (19/18) < 2 := by
  norm_num

/-- A six-element set of primes at least five contains an element at least 19. -/
lemma max_ge_nineteen {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) (hge : ∀ p ∈ S, 5 ≤ p)
    (hcard : S.card = 6) : 19 ≤ S.max' (Finset.card_pos.mp (by omega)) := by
  by_contra h
  push_neg at h
  have hsub : S ⊆ ({5, 7, 11, 13, 17} : Finset ℕ) := by
    intro p hp
    have hpS := hprime p hp
    have hp5 := hge p hp
    have hle : p ≤ 18 := by
      have := Finset.le_max' S p hp
      omega
    interval_cases p <;> first | (norm_num at hpS; done) | (norm_num; done)
  have hle := Finset.card_le_card hsub
  simp at hle
  omega

lemma max_ge_five {S : Finset ℕ} (hge : ∀ p ∈ S, 5 ≤ p)
    (hcard : S.card = 1) : 5 ≤ S.max' (Finset.card_pos.mp (by omega)) := by
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
  simp only [Finset.max'_singleton]
  exact hge p (by simp)

lemma max_ge_seven {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) (hge : ∀ p ∈ S, 5 ≤ p)
    (hcard : S.card = 2) : 7 ≤ S.max' (Finset.card_pos.mp (by omega)) := by
  by_contra h
  push_neg at h
  have hsub : S ⊆ ({5} : Finset ℕ) := by
    intro p hp
    have hpS := hprime p hp
    have h5 := hge p hp
    have hle : p ≤ 6 := by
      have := Finset.le_max' S p hp
      omega
    interval_cases p <;> first | (norm_num at hpS; done) | (norm_num; done)
  have hle := Finset.card_le_card hsub
  simp at hle
  omega

lemma max_ge_eleven {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) (hge : ∀ p ∈ S, 5 ≤ p)
    (hcard : S.card = 3) : 11 ≤ S.max' (Finset.card_pos.mp (by omega)) := by
  by_contra h
  push_neg at h
  have hsub : S ⊆ ({5, 7} : Finset ℕ) := by
    intro p hp
    have hpS := hprime p hp
    have h5 := hge p hp
    have hle : p ≤ 10 := by
      have := Finset.le_max' S p hp
      omega
    interval_cases p <;> first | (norm_num at hpS; done) | (norm_num; done)
  have hle := Finset.card_le_card hsub
  simp at hle
  omega

lemma max_ge_thirteen {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) (hge : ∀ p ∈ S, 5 ≤ p)
    (hcard : S.card = 4) : 13 ≤ S.max' (Finset.card_pos.mp (by omega)) := by
  by_contra h
  push_neg at h
  have hsub : S ⊆ ({5, 7, 11} : Finset ℕ) := by
    intro p hp
    have hpS := hprime p hp
    have h5 := hge p hp
    have hle : p ≤ 12 := by
      have := Finset.le_max' S p hp
      omega
    interval_cases p <;> first | (norm_num at hpS; done) | (norm_num; done)
  have hle := Finset.card_le_card hsub
  simp at hle
  omega

lemma max_ge_seventeen {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) (hge : ∀ p ∈ S, 5 ≤ p)
    (hcard : S.card = 5) : 17 ≤ S.max' (Finset.card_pos.mp (by omega)) := by
  by_contra h
  push_neg at h
  have hsub : S ⊆ ({5, 7, 11, 13} : Finset ℕ) := by
    intro p hp
    have hpS := hprime p hp
    have h5 := hge p hp
    have hle : p ≤ 16 := by
      have := Finset.le_max' S p hp
      omega
    interval_cases p <;> first | (norm_num at hpS; done) | (norm_num; done)
  have hle := Finset.card_le_card hsub
  simp at hle
  omega

def specPrime : ℕ → ℕ
  | 0 => 5
  | 1 => 7
  | 2 => 11
  | 3 => 13
  | 4 => 17
  | _ => 19

def specRatio : ℕ → ℚ
  | 0 => 5/4
  | 1 => 7/6
  | 2 => 11/10
  | 3 => 13/12
  | 4 => 17/16
  | _ => 19/18

def bound : ℕ → ℚ
  | 0 => 1
  | (k+1) => bound k * specRatio k

lemma bound_succ (k : ℕ) : bound (k+1) = bound k * specRatio k := rfl

lemma bound_six_lt_two : bound 6 < 2 := by
  norm_num [bound, specRatio]

lemma specRatio_eq (k : ℕ) (hk : k < 6) :
    specRatio k = (specPrime k : ℚ) / ((specPrime k : ℚ) - 1) := by
  interval_cases k <;> norm_num [specRatio, specPrime]

lemma ratio_antitone {x y : ℚ} (hx : 1 < x) (hxy : x ≤ y) :
    y / (y - 1) ≤ x / (x - 1) := by
  have hx0 : 0 < x - 1 := by linarith
  have hy0 : 0 < y - 1 := by linarith
  have h1 : 1 / (y - 1) ≤ 1 / (x - 1) := one_div_le_one_div_of_le hx0 (by linarith)
  have hy : y / (y - 1) = 1 + 1 / (y - 1) := by
    field_simp
    ring
  have hx' : x / (x - 1) = 1 + 1 / (x - 1) := by
    field_simp
    ring
  rw [hy, hx']
  linarith

lemma max_ge_spec (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) (hge : ∀ p ∈ S, 5 ≤ p)
    {k : ℕ} (hk : k < 6) (hcard : S.card = k+1) :
    specPrime k ≤ S.max' (Finset.card_pos.mp (by omega)) := by
  interval_cases k
  · simpa [specPrime] using max_ge_five hge hcard
  · simpa [specPrime] using max_ge_seven hprime hge hcard
  · simpa [specPrime] using max_ge_eleven hprime hge hcard
  · simpa [specPrime] using max_ge_thirteen hprime hge hcard
  · simpa [specPrime] using max_ge_seventeen hprime hge hcard
  · simpa [specPrime] using max_ge_nineteen hprime hge hcard

lemma specRatio_pos (k : ℕ) : 0 < specRatio k := by
  rcases k with _ | _ | _ | _ | _ | k <;> norm_num [specRatio]

lemma bound_pos : ∀ k, 0 < bound k
  | 0 => by norm_num [bound]
  | (k+1) => by
      rw [bound_succ]
      exact mul_pos (bound_pos k) (specRatio_pos k)

lemma prod_ratio_le (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) (hge : ∀ p ∈ S, 5 ≤ p)
    (hcard : S.card ≤ 6) :
    (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ≤ bound S.card := by
  revert hprime hge hcard
  refine Finset.induction_on_max S ?base ?step
  · intro hprime hge hcard
    simp [bound]
  · intro a s hlt ih hprime hge hcard
    rw [Finset.card_insert_of_notMem (fun h => lt_irrefl a (hlt a h))]
    have ha_not : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hprime_s : ∀ p ∈ s, p.Prime := fun p hp => hprime p (Finset.mem_insert_of_mem hp)
    have hge_s : ∀ p ∈ s, 5 ≤ p := fun p hp => hge p (Finset.mem_insert_of_mem hp)
    have hcard_eq : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha_not
    have hcard_s : s.card ≤ 6 := by rw [hcard_eq] at hcard; omega
    have hk : s.card < 6 := by rw [hcard_eq] at hcard; omega
    have ihs := ih hprime_s hge_s hcard_s
    have Hne : (insert a s).Nonempty := Finset.card_pos.mp (by rw [hcard_eq]; omega)
    have hmax : (insert a s).max' Hne = a := by
      apply le_antisymm
      · refine Finset.max'_le _ _ a ?_
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact le_rfl
        · exact le_of_lt (hlt x hx)
      · exact Finset.le_max' _ a (Finset.mem_insert_self a s)
    have hspec : specPrime s.card ≤ a := by
      have h1 := max_ge_spec (insert a s) hprime hge hk hcard_eq
      rwa [hmax] at h1
    have hratio : ((a : ℚ) / ((a : ℚ) - 1)) ≤ specRatio s.card := by
      rw [specRatio_eq s.card hk]
      apply ratio_antitone (x := (specPrime s.card : ℚ)) (y := (a : ℚ))
      · have h5 : 5 ≤ specPrime s.card := by
          interval_cases s.card <;> norm_num [specPrime]
        have h5z : (5 : ℚ) ≤ (specPrime s.card : ℚ) := by exact_mod_cast h5
        linarith
      · exact_mod_cast hspec
    have hprod_nonneg : (0 : ℚ) ≤ ∏ p ∈ s, ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply Finset.prod_nonneg
      intro p hp
      have h2 : (2 : ℚ) ≤ (p : ℚ) := by
        have := (hprime_s p hp).two_le
        exact_mod_cast this
      exact div_nonneg (by linarith) (by linarith)
    calc (∏ p ∈ insert a s, ((p : ℚ) / ((p : ℚ) - 1)))
        = ((a : ℚ) / ((a : ℚ) - 1)) * (∏ p ∈ s, ((p : ℚ) / ((p : ℚ) - 1))) := Finset.prod_insert ha_not
      _ ≤ specRatio s.card * bound s.card :=
          mul_le_mul hratio ihs hprod_nonneg (le_of_lt (specRatio_pos s.card))
      _ = bound (s.card + 1) := by
          rw [bound_succ, mul_comm]
lemma n_div_totient_eq_prod {n : ℕ} (hn : 0 < n) (hsf : Squarefree n) :
    (n : ℚ) / (n.totient : ℚ) = ∏ p ∈ n.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsf
  have hphi : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, hprod, Nat.div_self hn, one_mul]
  have hcast : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) := by
    calc (n : ℚ) = ((∏ p ∈ n.primeFactors, p : ℕ) : ℚ) := by rw [hprod]
      _ = ∏ p ∈ n.primeFactors, (p : ℚ) := by rw [Nat.cast_prod]
  have hden : ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℚ) =
      ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    push_cast [hp1]
    ring
  rw [hphi, hcast, hden, Finset.prod_div_distrib]

lemma gt_two_of_solution {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (h : k * n.totient = n - 1) : 2 < n := by
  by_contra hle
  push_neg at hle
  interval_cases n <;> simp at h <;> omega

lemma not_prime_of_solution {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (h : k * n.totient = n - 1) : ¬ n.Prime := by
  intro hp
  have hphi : n.totient = n - 1 := Nat.totient_prime hp
  rw [hphi] at h
  have hpos : 0 < n - 1 := by have := hp.two_le; omega
  have hk1 : k = 1 := by
    have h' : k * (n - 1) = 1 * (n - 1) := by simpa using h
    exact Nat.eq_of_mul_eq_mul_right hpos h'
  omega

lemma bound_le_six {k : ℕ} (hk : k ≤ 6) : bound k ≤ bound 6 := by
  interval_cases k <;> norm_num [bound, specRatio]

lemma bound_le_five {k : ℕ} (hk : k ≤ 5) : bound k ≤ bound 5 := by
  interval_cases k <;> norm_num [bound, specRatio]

lemma bound_five_lt_two : bound 5 < 2 := by
  norm_num [bound, specRatio]

lemma three_not_dvd_case {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (h : k * n.totient = n - 1) (hcard : n.primeFactors.card ≤ 6) (h3 : ¬ 3 ∣ n) :
    False := by
  have hn2 : 2 < n := gt_two_of_solution hn hk h
  have hsf : Squarefree n := squarefree_of_k_totient_eq (by omega : 1 ≤ k) hn h
  have hodd : Odd n := odd_of_k_totient_eq hk hn2 h
  have hprime : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hge : ∀ p ∈ n.primeFactors, 5 ≤ p := by
    intro p hp
    have hpp := hprime p hp
    have hp2 : p ≠ 2 := by
      intro heq
      have h2dvd : 2 ∣ n := by
        rw [← heq]
        exact Nat.dvd_of_mem_primeFactors hp
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2dvd)
    have hp3 : p ≠ 3 := by
      intro heq
      have h3dvd : 3 ∣ n := by
        rw [← heq]
        exact Nat.dvd_of_mem_primeFactors hp
      exact h3 h3dvd
    have hp4 : p ≠ 4 := by
      intro heq
      subst heq
      norm_num at hpp
    have := hpp.two_le
    omega
  have hprod_le := prod_ratio_le n.primeFactors hprime hge hcard
  have hbound : (∏ p ∈ n.primeFactors, ((p : ℚ) / ((p : ℚ) - 1))) ≤ bound 6 :=
    hprod_le.trans (bound_le_six hcard)
  have hlt_two : (n : ℚ) / (n.totient : ℚ) < 2 := by
    rw [n_div_totient_eq_prod hn hsf]
    exact lt_of_le_of_lt hbound bound_six_lt_two
  have hk_lt : (k : ℚ) < (n : ℚ) / (n.totient : ℚ) := by
    have hcast : (k : ℚ) * (n.totient : ℚ) = (n : ℚ) - 1 := by
      have := congrArg (fun x : ℕ => (x : ℚ)) h
      push_cast at this
      rw [Nat.cast_sub (by omega : 1 ≤ n)] at this
      exact this
    have hpos : (0 : ℚ) < (n.totient : ℚ) := by
      have := Nat.totient_pos.mpr hn
      exact_mod_cast this
    have hkq : (k : ℚ) = ((n : ℚ) - 1) / (n.totient : ℚ) := by
      rw [eq_div_iff (ne_of_gt hpos)]
      linarith [hcast]
    rw [hkq]
    exact div_lt_div_of_pos_right (by linarith) hpos
  have hkq : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  linarith

lemma three_dvd_case {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (h : k * n.totient = n - 1) (hcard : n.primeFactors.card ≤ 6) (h3 : 3 ∣ n) :
    False := by
  have hk4 : 4 ≤ k := LehmerObstructions.four_le_quotient_of_three_dvd hn hk h h3
  have hn2 : 2 < n := gt_two_of_solution hn hk h
  have hsf : Squarefree n := squarefree_of_k_totient_eq (by omega : 1 ≤ k) hn h
  have hodd : Odd n := odd_of_k_totient_eq hk hn2 h
  have h3prime : Nat.Prime 3 := by decide
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h3prime, h3, by omega⟩
  have hsplit : (∏ p ∈ n.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)))
      = (3/2) * ∏ p ∈ n.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [← Finset.insert_erase h3mem, Finset.prod_insert (Finset.notMem_erase 3 n.primeFactors)]
    norm_num
  have hprime_e : ∀ p ∈ n.primeFactors.erase 3, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hge_e : ∀ p ∈ n.primeFactors.erase 3, 5 ≤ p := by
    intro p hp
    have hpmem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
    have hpne : p ≠ 3 := Finset.ne_of_mem_erase hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hp2 : p ≠ 2 := by
      intro heq
      have h2dvd : 2 ∣ n := by
        rw [← heq]
        exact Nat.dvd_of_mem_primeFactors hpmem
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2dvd)
    have hp4 : p ≠ 4 := by
      intro heq
      subst heq
      norm_num at hpp
    have := hpp.two_le
    omega
  have hcard_e : (n.primeFactors.erase 3).card ≤ 5 := by
    rw [Finset.card_erase_of_mem h3mem]
    omega
  have hprod_e := prod_ratio_le (n.primeFactors.erase 3) hprime_e hge_e (by omega : (n.primeFactors.erase 3).card ≤ 6)
  have hbound_e : (∏ p ∈ n.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1))) ≤ bound 5 :=
    hprod_e.trans (bound_le_five hcard_e)
  have hlt_three : (n : ℚ) / (n.totient : ℚ) < 3 := by
    rw [n_div_totient_eq_prod hn hsf, hsplit]
    nlinarith [hbound_e, bound_five_lt_two]
  have hk_lt : (k : ℚ) < (n : ℚ) / (n.totient : ℚ) := by
    have hcast : (k : ℚ) * (n.totient : ℚ) = (n : ℚ) - 1 := by
      have := congrArg (fun x : ℕ => (x : ℚ)) h
      push_cast at this
      rw [Nat.cast_sub (by omega : 1 ≤ n)] at this
      exact this
    have hpos : (0 : ℚ) < (n.totient : ℚ) := by
      have := Nat.totient_pos.mpr hn
      exact_mod_cast this
    have hkq : (k : ℚ) = ((n : ℚ) - 1) / (n.totient : ℚ) := by
      rw [eq_div_iff (ne_of_gt hpos)]
      linarith [hcast]
    rw [hkq]
    exact div_lt_div_of_pos_right (by linarith) hpos
  have h4q : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk4
  linarith

theorem seven_le_omega {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (h : k * n.totient = n - 1) : 7 ≤ n.primeFactors.card := by
  by_contra hc
  push_neg at hc
  have hc6 : n.primeFactors.card ≤ 6 := by omega
  by_cases h3 : 3 ∣ n
  · exact three_dvd_case hn hk h hc6 h3
  · exact three_not_dvd_case hn hk h hc6 h3

end LehmerSeven
