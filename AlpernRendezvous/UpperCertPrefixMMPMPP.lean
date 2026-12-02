module

public import AlpernRendezvous.UpperCertData

/-!
# Upper-Bound DP Certificate Shard: Prefix `MMPMPP`

Kernel-checked upper-triangular row-sum and distance-preserving verification for the 20
generators with step prefix `MMPMPP` (rows `[141, 161)`, 4430 pairs).
-/

set_option autoImplicit false

@[expose] public section

namespace AlpernRendezvous

private theorem first_slice : checkRowsRange 141 15 = true := by
  decide +kernel
private theorem last_slice : checkRowsRange 156 5 = true := by
  decide +kernel

theorem upperCert_prefix_MMPMPP : checkRowsRange 141 20 = true := by
  have h0 : checkRowsRange 141 15 = true := first_slice
  have h1 : checkRowsRange 141 20 = true :=
    checkRowsRange_add 141 15 5 h0 last_slice
  exact h1

end AlpernRendezvous
