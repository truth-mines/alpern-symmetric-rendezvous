module

public import AlpernRendezvous.UpperCertData

/-!
# Upper-Bound DP Certificate Shard: Prefix `MMMPPM`

Kernel-checked upper-triangular row-sum and distance-preserving verification for the 18
generators with step prefix `MMMPPM` (rows `[8, 26)`, 6399 pairs).
-/

set_option autoImplicit false

@[expose] public section

namespace AlpernRendezvous

private theorem first_slice : checkRowsRange 8 9 = true := by
  decide +kernel
private theorem last_slice : checkRowsRange 17 9 = true := by
  decide +kernel

theorem upperCert_prefix_MMMPPM : checkRowsRange 8 18 = true := by
  have h0 : checkRowsRange 8 9 = true := first_slice
  have h1 : checkRowsRange 8 18 = true :=
    checkRowsRange_add 8 9 9 h0 last_slice
  exact h1

end AlpernRendezvous
