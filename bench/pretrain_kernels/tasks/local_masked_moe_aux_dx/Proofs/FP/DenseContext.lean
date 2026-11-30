import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DensePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000


structure Capacities (bounds : RegionName→Nat) : Prop where
  constantf1ebabb642 : 4 ≤ bounds "constantf1ebabb642"
  input0 : 512 ≤ bounds "input0"
  literal_nan : 1 ≤ bounds "literal_nan"
  vge : 32 ≤ bounds "vge"
  vto_copy : 512 ≤ bounds "vto_copy"
  vsigmoid : 512 ≤ bounds "vsigmoid"
  vsum_1 : 32 ≤ bounds "vsum_1"
  vadd : 32 ≤ bounds "vadd"
  vdiv : 512 ≤ bounds "vdiv"
  visnan : 512 ≤ bounds "visnan"
  vwhere : 512 ≤ bounds "vwhere"
  candidate_literal_nan : 1 ≤ bounds "candidate_literal_nan"
  candidate_vge : 32 ≤ bounds "candidate_vge"
  candidate_vto_copy : 512 ≤ bounds "candidate_vto_copy"
  candidate_vsigmoid : 512 ≤ bounds "candidate_vsigmoid"
  candidate_vsum_1 : 32 ≤ bounds "candidate_vsum_1"
  candidate_vadd : 32 ≤ bounds "candidate_vadd"
  candidate_vdiv : 512 ≤ bounds "candidate_vdiv"
  candidate_visnan : 512 ≤ bounds "candidate_visnan"
  candidate_vwhere : 512 ≤ bounds "candidate_vwhere"
def active0 : List RegionPair := [⟨"constantf1ebabb642","constantf1ebabb642",4⟩, ⟨"input0","input0",512⟩]

def writes0 : List RegionPair := []

theorem active_initial (s : State Word) : ReadsAgree active0 s s := by
  intro p included
  simp [active0] at included
  rcases included with h|h <;> subst p <;> intro i _ <;> rfl

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
