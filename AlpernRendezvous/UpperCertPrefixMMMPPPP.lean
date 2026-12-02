module

public import AlpernRendezvous.UpperCertData

/-!
# Upper-Bound DP Certificate Shard: Prefix `MMMPPPP`

Kernel-checked upper-triangular row-sum and distance-preserving verification for the 19
generators with step prefix `MMMPPPP` (rows `[54, 73)`, 5871 pairs).
-/

set_option autoImplicit false

@[expose] public section

namespace AlpernRendezvous

private theorem first_slice : checkRowsRange 54 10 = true := by
  decide +kernel
private theorem last_slice : checkRowsRange 64 9 = true := by
  decide +kernel

theorem upperCert_prefix_MMMPPPP : checkRowsRange 54 19 = true := by
  have h0 : checkRowsRange 54 10 = true := first_slice
  have h1 : checkRowsRange 54 19 = true :=
    checkRowsRange_add 54 10 9 h0 last_slice
  exact h1

end AlpernRendezvous
