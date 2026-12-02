import OmegaSeven

/-! Toward omega >= 8: seven-prime sets with product ratio above two. -/

set_option maxHeartbeats 2000000

namespace LehmerEight

open Finset

/-- In a seven-element set of primes at least five whose product ratio exceeds two,
every prime is at most 37. -/
lemma prime_le_thirtyseven (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (hge : ∀ p ∈ S, 5 ≤ p) (hcard : S.card = 7)
    (hratio : 2 < ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) :
    ∀ p ∈ S, p ≤ 37 := by
  intro p hp
  by_contra hle
  push_neg at hle
  have hpp := hprime p hp
  have hp38 : 38 ≤ p := by omega
  have hne38 : p ≠ 38 := by intro e; subst e; norm_num at hpp
  have hne39 : p ≠ 39 := by intro e; subst e; norm_num at hpp
  have hne40 : p ≠ 40 := by intro e; subst e; norm_num at hpp
  have hp41 : 41 ≤ p := by omega
  have hsplit : ∏ x ∈ S, ((x : ℚ) / ((x : ℚ) - 1))
      = ((p : ℚ) / ((p : ℚ) - 1)) * ∏ x ∈ S.erase p, ((x : ℚ) / ((x : ℚ) - 1)) := by
    conv_lhs => rw [← Finset.insert_erase hp]
    rw [Finset.prod_insert (Finset.notMem_erase p S)]
  have hprime_e : ∀ x ∈ S.erase p, x.Prime := fun x hx => hprime x (Finset.mem_of_mem_erase hx)
  have hge_e : ∀ x ∈ S.erase p, 5 ≤ x := fun x hx => hge x (Finset.mem_of_mem_erase hx)
  have hcard_eq : (S.erase p).card = 6 := by
    rw [Finset.card_erase_of_mem hp, hcard]
  have hb0 := LehmerSeven.prod_ratio_le (S.erase p) hprime_e hge_e (by omega)
  have hb : ∏ x ∈ S.erase p, ((x : ℚ) / ((x : ℚ) - 1)) ≤ LehmerSeven.bound 6 := by
    have h := hb0
    rwa [hcard_eq] at h
  have hfp : ((p : ℚ) / ((p : ℚ) - 1)) ≤ (41 : ℚ) / 40 := by
    have h41 : (41 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp41
    have h40 : (40 : ℚ) ≤ (p : ℚ) - 1 := by linarith
    have hpos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    have hle : 1 / ((p : ℚ) - 1) ≤ 1 / 40 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 40) h40
    have heq : (p : ℚ) / ((p : ℚ) - 1) = 1 + 1 / ((p : ℚ) - 1) := by
      field_simp
      ring
    have h41' : (41 : ℚ) / 40 = 1 + 1 / 40 := by norm_num
    rw [heq, h41']
    linarith
  have hnonneg : (0 : ℚ) ≤ ∏ x ∈ S.erase p, ((x : ℚ) / ((x : ℚ) - 1)) := by
    apply Finset.prod_nonneg
    intro x hx
    have hx5 : (5 : ℚ) ≤ (x : ℚ) := by
      have := hge_e x hx
      exact_mod_cast this
    exact div_nonneg (by linarith) (by linarith)
  have hle_prod : ∏ x ∈ S, ((x : ℚ) / ((x : ℚ) - 1)) < 2 := by
    rw [hsplit]
    have hmul : ((p : ℚ) / ((p : ℚ) - 1)) * ∏ x ∈ S.erase p, ((x : ℚ) / ((x : ℚ) - 1))
        ≤ (41 / 40 : ℚ) * LehmerSeven.bound 6 :=
      mul_le_mul hfp hb hnonneg (by norm_num)
    have hlt : (41 / 40 : ℚ) * LehmerSeven.bound 6 < 2 := by
      norm_num [LehmerSeven.bound, LehmerSeven.specRatio]
    linarith
  linarith [hratio, hle_prod]

def T : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29, 31, 37}

def good : Finset (Finset ℕ) :=
  (T.powerset.filter (fun U => U.card = 7)).filter
    (fun U => 2 * (∏ p ∈ U, (p - 1)) < (∏ p ∈ U, p))

lemma good_eq : good = ({{5, 7, 11, 13, 17, 19, 23}, {5, 7, 11, 13, 17, 19, 29},
    {5, 7, 11, 13, 17, 19, 31}, {5, 7, 11, 13, 17, 19, 37}} : Finset (Finset ℕ)) := by
  decide

lemma seven_candidates {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) (hge : ∀ p ∈ S, 5 ≤ p)
    (hsub : S ⊆ T) (hcard : S.card = 7)
    (hr : 2 < ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) :
    S = ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ) ∨
    S = ({5, 7, 11, 13, 17, 19, 29} : Finset ℕ) ∨
    S = ({5, 7, 11, 13, 17, 19, 31} : Finset ℕ) ∨
    S = ({5, 7, 11, 13, 17, 19, 37} : Finset ℕ) := by
  have hpos : (0 : ℚ) < ∏ p ∈ S, ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have h5 : (5 : ℚ) ≤ (p : ℚ) := by
      have := hge p hp
      exact_mod_cast this
    linarith
  have hdiv : (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)))
      = (∏ p ∈ S, (p : ℚ)) / (∏ p ∈ S, ((p : ℚ) - 1)) := Finset.prod_div_distrib _ _
  have hq : 2 * (∏ p ∈ S, ((p : ℚ) - 1)) < ∏ p ∈ S, (p : ℚ) := by
    rw [hdiv] at hr
    rw [lt_div_iff₀ hpos] at hr
    linarith
  have hcast1 : ((∏ p ∈ S, (p - 1) : ℕ) : ℚ) = ∏ p ∈ S, ((p : ℚ) - 1) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := (hprime p hp).one_lt.le
    push_cast [hp1]
    ring
  have hcast2 : ((∏ p ∈ S, p : ℕ) : ℚ) = ∏ p ∈ S, (p : ℚ) := by
    rw [Nat.cast_prod]
  have hnat : 2 * (∏ p ∈ S, (p - 1)) < (∏ p ∈ S, p) := by
    have h1 : ((2 * (∏ p ∈ S, (p - 1)) : ℕ) : ℚ) < ((∏ p ∈ S, p : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hcast1, hcast2]
      exact hq
    exact_mod_cast h1
  have hmem1 : S ∈ T.powerset := Finset.mem_powerset.mpr hsub
  have hmem2 : S ∈ T.powerset.filter (fun U => U.card = 7) :=
    Finset.mem_filter.mpr ⟨hmem1, hcard⟩
  have hmem3 : S ∈ good := Finset.mem_filter.mpr ⟨hmem2, hnat⟩
  rw [good_eq] at hmem3
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem3
  tauto

lemma bound_seven_lt_three : LehmerSeven.bound 7 < 3 := by
  norm_num [LehmerSeven.bound, LehmerSeven.specRatio]

def specPrime7 : ℕ → ℕ
  | 0 => 5
  | 1 => 7
  | 2 => 11
  | 3 => 13
  | 4 => 17
  | 5 => 19
  | _ => 23

def specRatio7 : ℕ → ℚ
  | 0 => 5/4
  | 1 => 7/6
  | 2 => 11/10
  | 3 => 13/12
  | 4 => 17/16
  | 5 => 19/18
  | _ => 23/22

def bound7 : ℕ → ℚ
  | 0 => 1
  | (k+1) => bound7 k * specRatio7 k

lemma bound7_seven_lt_three : bound7 7 < 3 := by
  norm_num [bound7, specRatio7]

lemma bound7_le_six {k : ℕ} (hk : k ≤ 6) : bound7 k ≤ bound7 6 := by
  interval_cases k <;> norm_num [bound7, specRatio7]

lemma specRatio7_pos (k : ℕ) : 0 < specRatio7 k := by
  rcases k with _ | _ | _ | _ | _ | _ | k <;> norm_num [specRatio7]

lemma bound7_pos : ∀ k, 0 < bound7 k
  | 0 => by norm_num [bound7]
  | (k+1) => by
      rw [show bound7 (k+1) = bound7 k * specRatio7 k from rfl]
      exact mul_pos (bound7_pos k) (specRatio7_pos k)

lemma max_ge_twentythree {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) (hge : ∀ p ∈ S, 5 ≤ p)
    (hcard : S.card = 7) : 23 ≤ S.max' (Finset.card_pos.mp (by omega)) := by
  by_contra h
  push_neg at h
  have hsub : S ⊆ ({5, 7, 11, 13, 17, 19} : Finset ℕ) := by
    intro p hp
    have hpS := hprime p hp
    have h5 := hge p hp
    have hle : p ≤ 22 := by
      have := Finset.le_max' S p hp
      omega
    interval_cases p <;> first | (norm_num at hpS; done) | (norm_num; done)
  have hle := Finset.card_le_card hsub
  simp at hle
  omega

lemma max_ge_spec7 (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) (hge : ∀ p ∈ S, 5 ≤ p)
    {k : ℕ} (hk : k < 7) (hcard : S.card = k+1) :
    specPrime7 k ≤ S.max' (Finset.card_pos.mp (by omega)) := by
  interval_cases k
  · simpa [specPrime7] using LehmerSeven.max_ge_five hge hcard
  · simpa [specPrime7] using LehmerSeven.max_ge_seven hprime hge hcard
  · simpa [specPrime7] using LehmerSeven.max_ge_eleven hprime hge hcard
  · simpa [specPrime7] using LehmerSeven.max_ge_thirteen hprime hge hcard
  · simpa [specPrime7] using LehmerSeven.max_ge_seventeen hprime hge hcard
  · simpa [specPrime7] using LehmerSeven.max_ge_nineteen hprime hge hcard
  · simpa [specPrime7] using max_ge_twentythree hprime hge hcard

lemma prod_ratio_le7 (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) (hge : ∀ p ∈ S, 5 ≤ p)
    (hcard : S.card ≤ 7) :
    (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ≤ bound7 S.card := by
  revert hprime hge hcard
  refine Finset.induction_on_max S ?base ?step
  · intro hprime hge hcard
    simp [bound7]
  · intro a s hlt ih hprime hge hcard
    rw [Finset.card_insert_of_notMem (fun h => lt_irrefl a (hlt a h))]
    have ha_not : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hprime_s : ∀ p ∈ s, p.Prime := fun p hp => hprime p (Finset.mem_insert_of_mem hp)
    have hge_s : ∀ p ∈ s, 5 ≤ p := fun p hp => hge p (Finset.mem_insert_of_mem hp)
    have hcard_eq : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha_not
    have hcard_s : s.card ≤ 7 := by rw [hcard_eq] at hcard; omega
    have hk : s.card < 7 := by rw [hcard_eq] at hcard; omega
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
    have hspec : specPrime7 s.card ≤ a := by
      have h1 := max_ge_spec7 (insert a s) hprime hge hk hcard_eq
      rwa [hmax] at h1
    have hratio : ((a : ℚ) / ((a : ℚ) - 1)) ≤ specRatio7 s.card := by
      rw [show specRatio7 s.card = (specPrime7 s.card : ℚ) / ((specPrime7 s.card : ℚ) - 1) by
        interval_cases s.card <;> norm_num [specRatio7, specPrime7]]
      apply LehmerSeven.ratio_antitone (x := (specPrime7 s.card : ℚ)) (y := (a : ℚ))
      · have h5 : 5 ≤ specPrime7 s.card := by
          interval_cases s.card <;> norm_num [specPrime7]
        have h5z : (5 : ℚ) ≤ (specPrime7 s.card : ℚ) := by exact_mod_cast h5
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
      _ ≤ specRatio7 s.card * bound7 s.card :=
          mul_le_mul hratio ihs hprod_nonneg (le_of_lt (specRatio7_pos s.card))
      _ = bound7 (s.card + 1) := by
          rw [show bound7 (s.card+1) = bound7 s.card * specRatio7 s.card from rfl, mul_comm]

lemma three_dvd_case7 {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (h : k * n.totient = n - 1) (hcard : n.primeFactors.card = 7) (h3 : 3 ∣ n) :
    False := by
  have hk4 : 4 ≤ k := LehmerObstructions.four_le_quotient_of_three_dvd hn hk h h3
  have hn2 : 2 < n := LehmerSeven.gt_two_of_solution hn hk h
  have hsf : Squarefree n := squarefree_of_k_totient_eq (by omega : 1 ≤ k) hn h
  have hodd : Odd n := odd_of_k_totient_eq hk hn2 h
  have h3prime : Nat.Prime 3 := by decide
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h3prime, h3, by omega⟩
  have hsplit : (∏ p ∈ n.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)))
      = (3/2) * ∏ p ∈ n.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) := by
    conv_lhs => rw [← Finset.insert_erase h3mem]
    rw [Finset.prod_insert (Finset.notMem_erase 3 n.primeFactors)]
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
  have hcard_eq : (n.primeFactors.erase 3).card = 6 := by
    rw [Finset.card_erase_of_mem h3mem, hcard]
  have hcard_e : (n.primeFactors.erase 3).card ≤ 6 := by omega
  have hb0 := LehmerSeven.prod_ratio_le (n.primeFactors.erase 3) hprime_e hge_e hcard_e
  have hb : (∏ p ∈ n.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1))) ≤ LehmerSeven.bound 6 := by
    have h := hb0
    rwa [hcard_eq] at h
  have hratio : (∏ p ∈ n.primeFactors, ((p : ℚ) / ((p : ℚ) - 1))) < 3 := by
    rw [hsplit]
    have hlt : (3/2 : ℚ) * LehmerSeven.bound 6 < 3 := by nlinarith [LehmerSeven.bound_six_lt_two]
    nlinarith [hb, hlt]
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
  have hratio_eq := LehmerSeven.n_div_totient_eq_prod hn hsf
  have hk3 : (k : ℚ) < 3 := by
    rw [hratio_eq] at hk_lt
    exact lt_trans hk_lt hratio
  have h4q : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk4
  linarith

lemma three_not_dvd_case7 {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (h : k * n.totient = n - 1) (hcard : n.primeFactors.card = 7) (h3 : ¬ 3 ∣ n) :
    False := by
  have hn2 : 2 < n := LehmerSeven.gt_two_of_solution hn hk h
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
  have hb0 := prod_ratio_le7 n.primeFactors hprime hge (by omega : n.primeFactors.card ≤ 7)
  have hb : (∏ p ∈ n.primeFactors, ((p : ℚ) / ((p : ℚ) - 1))) ≤ bound7 7 := by
    have h := hb0
    rwa [hcard] at h
  have hlt3 : (n : ℚ) / (n.totient : ℚ) < 3 := by
    rw [LehmerSeven.n_div_totient_eq_prod hn hsf]
    exact lt_of_le_of_lt hb bound7_seven_lt_three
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
  have hk3 : (k : ℚ) < 3 := lt_trans hk_lt hlt3
  have hk2 : k = 2 := by
    have h2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have : (k : ℕ) ≤ 2 := by
      by_contra hcon
      push_neg at hcon
      have h3k : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hcon
      linarith
    omega
  subst hk2
  have hratio2 : (2 : ℚ) < (n : ℚ) / (n.totient : ℚ) := by
    have hcast : (2 : ℚ) * (n.totient : ℚ) = (n : ℚ) - 1 := by
      have := congrArg (fun x : ℕ => (x : ℚ)) h
      push_cast at this
      rw [Nat.cast_sub (by omega : 1 ≤ n)] at this
      exact this
    have hpos : (0 : ℚ) < (n.totient : ℚ) := by
      have := Nat.totient_pos.mpr hn
      exact_mod_cast this
    have heq : (n : ℚ) = 2 * (n.totient : ℚ) + 1 := by linarith
    rw [heq]
    have hsplit : (2 * (n.totient : ℚ) + 1) / (n.totient : ℚ) = 2 + 1 / (n.totient : ℚ) := by
      field_simp
    rw [hsplit]
    have : (0 : ℚ) < 1 / (n.totient : ℚ) := by positivity
    linarith
  have hratio2' : (2 : ℚ) < ∏ p ∈ n.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rwa [LehmerSeven.n_div_totient_eq_prod hn hsf] at hratio2
  have hle37 := prime_le_thirtyseven n.primeFactors hprime hge hcard hratio2'
  have hsub : n.primeFactors ⊆ T := by
    intro p hp
    have hpp := hprime p hp
    have h5 := hge p hp
    have h37 := hle37 p hp
    interval_cases p <;> first | (simp [T]; done) | (norm_num at hpp; done)
  have hcand := seven_candidates hprime hge hsub hcard hratio2'
  have hphi : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsf,
      Nat.div_self hn, one_mul]
  have hnprod : n = ∏ p ∈ n.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsf).symm
  rcases hcand with hS | hS | hS | hS
  · have hf := h
    rw [hphi] at hf
    rw [hS] at hf
    have hn' := hnprod
    rw [hS] at hn'
    rw [hn'] at hf
    norm_num [Finset.prod_insert] at hf
  · have hf := h
    rw [hphi] at hf
    rw [hS] at hf
    have hn' := hnprod
    rw [hS] at hn'
    rw [hn'] at hf
    norm_num [Finset.prod_insert] at hf
  · have hf := h
    rw [hphi] at hf
    rw [hS] at hf
    have hn' := hnprod
    rw [hS] at hn'
    rw [hn'] at hf
    norm_num [Finset.prod_insert] at hf
  · have hf := h
    rw [hphi] at hf
    rw [hS] at hf
    have hn' := hnprod
    rw [hS] at hn'
    rw [hn'] at hf
    norm_num [Finset.prod_insert] at hf

theorem eight_le_omega {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (h : k * n.totient = n - 1) : 8 ≤ n.primeFactors.card := by
  by_contra hc
  push_neg at hc
  have h7 := LehmerSeven.seven_le_omega hn hk h
  have hc7 : n.primeFactors.card ≤ 7 := by omega
  have hcard : n.primeFactors.card = 7 := by omega
  by_cases h3 : 3 ∣ n
  · exact three_dvd_case7 hn hk h hcard h3
  · exact three_not_dvd_case7 hn hk h hcard h3

end LehmerEight
