module

public import AlpernRendezvous.UpperCertData

/-!
# Upper-Bound DP Certificate Shard: Prefix `MMPP`

Kernel-checked upper-triangular row-sum and distance-preserving verification for the 48
generators with step prefix `MMPP` (rows `[161, 209)`, 9000 pairs).
-/

set_option autoImplicit false

@[expose] public section

namespace AlpernRendezvous

private theorem first_slice : checkRowsRange 161 16 = true := by
  decide +kernel
private theorem middle_slice : checkRowsRange 177 18 = true := by
  decide +kernel
private theorem last_slice : checkRowsRange 195 14 = true := by
  decide +kernel

theorem upperCert_prefix_MMPP : checkRowsRange 161 48 = true := by
  have h0 : checkRowsRange 161 16 = true := first_slice
  have h1 : checkRowsRange 161 34 = true :=
    checkRowsRange_add 161 16 18 h0 middle_slice
  have h2 : checkRowsRange 161 48 = true :=
    checkRowsRange_add 161 34 14 h1 last_slice
  exact h2

end AlpernRendezvous
