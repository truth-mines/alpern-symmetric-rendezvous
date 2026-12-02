module

public import AlpernRendezvous.UpperCertData

/-!
# Upper-Bound DP Certificate Shard: Prefix `MMPMPMM`

Kernel-checked upper-triangular row-sum and distance-preserving verification for the 11
generators with step prefix `MMPMPMM` (rows `[101, 112)`, 2926 pairs).
-/

set_option autoImplicit false

@[expose] public section

namespace AlpernRendezvous

theorem upperCert_prefix_MMPMPMM : checkRowsRange 101 11 = true := by
  decide +kernel

end AlpernRendezvous
