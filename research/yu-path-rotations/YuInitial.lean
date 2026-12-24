import ChunkedCertificate
import YuMoreCore

namespace YuMore

theorem initial : Good 2048 YuExtended.checkpoint16 := by
  change YuExtended.Good 2048 YuExtended.checkpoint16
  have start : YuExtended.Good 0 YuExtended.checkpoint0 := ⟨List.Perm.nil, List.IsChain.nil⟩
  have checked : YuExtended.Good (0+2^11) YuExtended.checkpoint16 ∧
      ∀ m, 0 ≤ m → m ≤ 0+2^11 → 0 < yuCount m := YuExtended.run_ok 11 0 YuExtended.checkpoint0 YuExtended.checkpoint16 start YuExtended.run11_0
  exact checked.1

end YuMore
