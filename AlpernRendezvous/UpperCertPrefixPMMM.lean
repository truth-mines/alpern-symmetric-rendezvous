module

public import AlpernRendezvous.UpperCertData

/-!
# Upper-Bound DP Certificate Shard: Prefix `PMMM`

Kernel-checked upper-triangular row-sum and distance-preserving verification for the 72
generators with step prefix `PMMM` (rows `[300, 372)`, 2628 pairs).
-/

set_option autoImplicit false

@[expose] public section

namespace AlpernRendezvous

theorem upperCert_prefix_PMMM : checkRowsRange 300 72 = true := by
  decide +kernel

end AlpernRendezvous
