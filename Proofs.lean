import Theorem

/-! Recheck the public statements and report their kernel dependencies. -/
open Diagonal

#check second_order
#check K_upper
#check K_lower
#check K_shortened
#check strict_coefficient
#print axioms Diagonal.second_order
#print axioms Diagonal.packing
#print axioms Diagonal.K_upper
#print axioms Diagonal.K_lower
#print axioms Diagonal.K_shortened
#print axioms Diagonal.strict_coefficient
