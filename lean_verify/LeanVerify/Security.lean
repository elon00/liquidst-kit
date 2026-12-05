import LeanVerify.Invariants
namespace LeanVerify
theorem liquidst_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : liquidst_kitMint st amt val = none := by
  simp [liquidst_kitMint, hLock]

theorem liquidst_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * liquidst_kitUnitCostWei) : liquidst_kitMint st amt val = none := by
  unfold liquidst_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem liquidst_kit_zero_owner_rejected (st : ContractState) :
    liquidst_kitAcceptOwner st 0 = none := by
  simp [liquidst_kitAcceptOwner]
end LeanVerify
