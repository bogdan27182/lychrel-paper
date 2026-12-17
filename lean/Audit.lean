import Lychrel

-- The statements formalized from the paper, and the axioms each proof depends on.
-- Only Lean's three standard axioms should appear: propext, Classical.choice, Quot.sound.

#check @Lychrel.shorter_seed_iff
#check @Lychrel.shorter_seed_first_visit
#check @Lychrel.last_gain
#check @Lychrel.run_bound
#check @Lychrel.decimal_run_le_four

#print axioms Lychrel.shorter_seed_iff
#print axioms Lychrel.shorter_seed_first_visit
#print axioms Lychrel.last_gain
#print axioms Lychrel.run_bound
#print axioms Lychrel.decimal_run_le_four
#print axioms Lychrel.q_double
