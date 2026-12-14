import RealFPGridN6.Shards
import RealFPGridN6.Sha256

/-! Tests (DRAFT, wip-n6-shards): `resolveKeys` (exactly one base entry per root, overrides win) and
SHA-256 test vectors (FIPS 180-4 examples). -/

open RealFP.Grid

namespace RealFP.N6.ShardTests

/-- Base keys in any order, one override: the override wins for root 1. -/
theorem resolve_basic : resolveKeys 3 [2, 0, 1] [1] = some #[(false, 1), (true, 0), (false, 0)] := by decide +kernel

/-- A missing root (no base entry for 2). -/
theorem resolve_missing : resolveKeys 3 [0, 1] [] = none := by decide +kernel

/-- A duplicate base entry. -/
theorem resolve_dup_base : resolveKeys 2 [0, 1, 1] [] = none := by decide +kernel

/-- A duplicate override. -/
theorem resolve_dup_ovr : resolveKeys 2 [0, 1] [1, 1] = none := by decide +kernel

/-- A key out of range. -/
theorem resolve_range : resolveKeys 2 [0, 1] [2] = none := by decide +kernel

theorem sha_abc : Sha256.hex "abc".toUTF8 =
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" := by native_decide

theorem sha_empty : Sha256.hex "".toUTF8 =
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" := by native_decide

theorem sha_448 : Sha256.hex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 =
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" := by native_decide

end RealFP.N6.ShardTests
