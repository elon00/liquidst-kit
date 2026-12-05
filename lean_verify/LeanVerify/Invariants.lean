import LeanVerify.Transitions
namespace LeanVerify
def liquidst_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= liquidst_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
