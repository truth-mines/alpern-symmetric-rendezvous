module

public import AlpernRendezvous.UpperCertData

/-!
# Upper-Bound DP Certificate Shard: Prefix `MMMPPPM`

Kernel-checked upper-triangular row-sum and distance-preserving verification for the 28
generators with step prefix `MMMPPPM` (rows `[26, 54)`, 9310 pairs).
-/

set_option autoImplicit false

@[expose] public section

namespace AlpernRendezvous

private theorem first_slice : checkRowsRange 26 9 = true := by
  decide +kernel
private theorem middle_slice : checkRowsRange 35 10 = true := by
  decide +kernel
private theorem last_slice : checkRowsRange 45 9 = true := by
  decide +kernel

theorem upperCert_prefix_MMMPPPM : checkRowsRange 26 28 = true := by
  have h0 : checkRowsRange 26 9 = true := first_slice
  have h1 : checkRowsRange 26 19 = true :=
    checkRowsRange_add 26 9 10 h0 middle_slice
  have h2 : checkRowsRange 26 28 = true :=
    checkRowsRange_add 26 19 9 h1 last_slice
  exact h2

end AlpernRendezvous
