import Witness

open Davenport

#print axioms fourier_eight_lower
#print axioms nu_eight_lower
#print axioms nu_seven_lower
#print axioms nu_nine_lower
#print axioms base_witness
#print axioms davenport_exact

example : isDavenport 12 20 := davenport_exact 12 (by decide) (by decide)
example : isDavenport 13 21 := davenport_exact 13 (by decide) (by decide)
example : isDavenport 14 22 := davenport_exact 14 (by decide) (by decide)
example : isDavenport 15 23 := davenport_exact 15 (by decide) (by decide)
example : isDavenport 16 24 := davenport_exact 16 (by decide) (by decide)
example : isDavenport 17 25 := davenport_exact 17 (by decide) (by decide)
