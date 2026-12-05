import LeanVerify.Correctness
namespace LeanVerify
def liquidst_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (liquidst_kitMint liquidst_kitInit 2 (2 * liquidst_kitUnitCostWei)).isSome = true := by decide
example : liquidst_kitMint { liquidst_kitInit with locked := 2 } 1 liquidst_kitUnitCostWei = none := by decide
example : liquidst_kitAcceptOwner liquidst_kitInit 0 = none := by decide
end LeanVerify
