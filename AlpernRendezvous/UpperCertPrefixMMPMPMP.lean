module

public import AlpernRendezvous.UpperCertData

/-!
# Upper-Bound DP Certificate Shard: Prefix `MMPMPMP`

Kernel-checked upper-triangular row-sum and distance-preserving verification for the 29
generators with step prefix `MMPMPMP` (rows `[112, 141)`, 7134 pairs).
-/

set_option autoImplicit false

@[expose] public section

namespace AlpernRendezvous

private theorem first_slice : checkRowsRange 112 13 = true := by
  decide +kernel
private theorem middle_slice : checkRowsRange 125 14 = true := by
  decide +kernel
private theorem last_slice : checkRowsRange 139 2 = true := by
  decide +kernel

theorem upperCert_prefix_MMPMPMP : checkRowsRange 112 29 = true := by
  have h0 : checkRowsRange 112 13 = true := first_slice
  have h1 : checkRowsRange 112 27 = true :=
    checkRowsRange_add 112 13 14 h0 middle_slice
  have h2 : checkRowsRange 112 29 = true :=
    checkRowsRange_add 112 27 2 h1 last_slice
  exact h2

end AlpernRendezvous
