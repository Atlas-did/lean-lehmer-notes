import LehmerResearch
import OmegaSeven
import LehmerObstructions
import A037225Constraints

-- Boundary cases excluded by the hypotheses.
example : 2 * (0 : ℕ).totient = 0 - 1 := by norm_num
example : 1 * (3 : ℕ).totient = 3 - 1 := by
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
example : (3 : ℕ).totient ∣ 3 - 1 := by
  simpa only [Nat.totient_prime (by norm_num : Nat.Prime 3)] using (dvd_refl (3 - 1 : ℕ))

#print axioms two_mul_totient_mul_ne_sub_one
#print axioms totient_mul_ne_half_pred_odd
#print axioms lehmer_three_key
#print axioms lehmer_three_primes_ne
#print axioms totient_three_primes_ne
#print axioms lehmer_four_key
#print axioms two_mul_ne_sub_one_of_two_dvd
#print axioms lehmer_four_ordered
#print axioms lehmer_five_key
#print axioms lehmer_five_positive_coefficient
#print axioms lehmer_five_coefficient_bound
#print axioms lehmer_five_smallest_prime_eq_three
#print axioms lehmer_five_second_prime_le_eleven
#print axioms lehmer_tail_bound
#print axioms lehmer_five_ordered
#print axioms totient_five_ordered_ne
#print axioms squarefree_five_prime_factors_ordered
#print axioms totient_ne_half_pred_of_squarefree_five
#print axioms squarefree_of_two_mul_totient_eq
#print axioms totient_five_prime_factors_ne
#print axioms a037225_five_prime_factors
#print axioms totient_four_ordered_ne
#print axioms totient_ordered_prime_list_ne
#print axioms totient_ne_of_squarefree_small_omega
#print axioms totient_ne_of_small_omega
#print axioms six_le_prime_factors_card_of_two_totient_eq
#print axioms a037225_small_omega
#print axioms prime_dvd_totient_of_sq_dvd
#print axioms squarefree_of_two_totient_eq
#print axioms odd_of_two_totient_eq
#print axioms k_totient_two_ne
#print axioms odd_of_k_totient_eq
#print axioms squarefree_of_k_totient_eq
#print axioms k_totient_three_ne
#print axioms k_totient_four_ordered
#print axioms LehmerK.five_factor_bound
#print axioms LehmerK.odd_prime_list_bound
#print axioms LehmerK.totient_lower_bound
#print axioms LehmerK.odd_of_solution
#print axioms LehmerK.quotient_le_two
#print axioms LehmerK.k_totient_ne_of_small_omega
#print axioms LehmerK.totient_not_dvd_pred
#print axioms LehmerK.six_le_prime_factors_card
#print axioms LehmerK.a037225_small_omega

-- omega >= 7 (new in 0.2.0)
#print axioms LehmerSeven.seven_le_omega
#print axioms LehmerSeven.three_not_dvd_case
#print axioms LehmerSeven.three_dvd_case
#print axioms LehmerSeven.prod_ratio_le
#print axioms LehmerObstructions.quotient_mod_three
#print axioms LehmerObstructions.four_le_quotient_of_three_dvd

-- A037225 constraints (new in 0.3.0)
#print axioms LehmerA037225.omega_ge_seven_of_dvd
#print axioms LehmerA037225.h4_counterexample_constraints

-- 2-adic constraints
#print axioms LehmerA037225.pow_two_dvd_pred
#print axioms LehmerA037225.h4_mod_256
