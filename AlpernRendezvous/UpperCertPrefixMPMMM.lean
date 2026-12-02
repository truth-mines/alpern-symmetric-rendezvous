module

public import AlpernRendezvous.UpperCertData

/-!
# Upper-Bound DP Certificate Shard: Prefix `MPMMM`

Kernel-checked upper-triangular row-sum and distance-preserving verification for the 58
generators with step prefix `MPMMM` (rows `[209, 267)`, 7801 pairs).
-/

set_option autoImplicit false

@[expose] public section

namespace AlpernRendezvous

private theorem first_slice : checkRowsRange 209 22 = true := by
  decide +kernel
private theorem middle_slice : checkRowsRange 231 26 = true := by
  decide +kernel
private theorem last_slice : checkRowsRange 257 10 = true := by
  decide +kernel

theorem upperCert_prefix_MPMMM : checkRowsRange 209 58 = true := by
  have h0 : checkRowsRange 209 22 = true := first_slice
  have h1 : checkRowsRange 209 48 = true :=
    checkRowsRange_add 209 22 26 h0 middle_slice
  have h2 : checkRowsRange 209 58 = true :=
    checkRowsRange_add 209 48 10 h1 last_slice
  exact h2

end AlpernRendezvous
