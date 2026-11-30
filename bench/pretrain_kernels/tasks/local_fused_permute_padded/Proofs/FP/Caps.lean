import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Flow

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 negativeInput sample initialWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model stored_bf16 stored_real SignedBF16)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 28000000
set_option linter.unusedSimpArgs false

structure Caps (b : RegionName→Nat) : Prop where
  parameter0 : 32768≤b "parameter0"
  input0 : 524288≤b "input0"
  out : 3801088≤b "out"
  vtopk_value : 256≤b "vtopk_value"
  vtopk_index : 256≤b "vtopk_index"
  vscatter : 32768≤b "vscatter"
  vto_copy_5 : 524288≤b "vto_copy_5"
  vto_copy_6 : 32768≤b "vto_copy_6"
  vsum_3 : 128≤b "vsum_3"
  vadd_2 : 128≤b "vadd_2"
  vsub_3 : 128≤b "vsub_3"
  vfloor_divide_1 : 128≤b "vfloor_divide_1"
  vmul_1 : 128≤b "vmul_1"
  vcumsum_2 : 128≤b "vcumsum_2"
  vsub_4 : 128≤b "vsub_4"
  vto_copy_7 : 32768≤b "vto_copy_7"
  vcumsum_3 : 32768≤b "vcumsum_3"
  vsub_5 : 32768≤b "vsub_5"
  vadd_3 : 32768≤b "vadd_3"
  vwhere_4 : 32768≤b "vwhere_4"
  veq : 60817408≤b "veq"
  vwhere_5 : 60817408≤b "vwhere_5"
  vsum_4 : 1856≤b "vsum_4"
  vany_2 : 1856≤b "vany_2"
  vindex : 3801088≤b "vindex"
  vwhere_6 : 3801088≤b "vwhere_6"
  candidate_vtopk_value : 256≤b "candidate_vtopk_value"
  candidate_vtopk_index : 256≤b "candidate_vtopk_index"
  candidate_vscatter : 32768≤b "candidate_vscatter"
  candidate_vto_copy_5 : 524288≤b "candidate_vto_copy_5"
  candidate_vto_copy_6 : 32768≤b "candidate_vto_copy_6"
  candidate_vto_copy_7 : 32768≤b "candidate_vto_copy_7"
  candidate_vto_copy_8 : 32768≤b "candidate_vto_copy_8"
  candidate_vsum_3 : 128≤b "candidate_vsum_3"
  candidate_vadd_2 : 128≤b "candidate_vadd_2"
  candidate_vsub_3 : 128≤b "candidate_vsub_3"
  candidate_vfloor_divide_1 : 128≤b "candidate_vfloor_divide_1"
  candidate_vmul_1 : 128≤b "candidate_vmul_1"
  candidate_vcumsum_2 : 128≤b "candidate_vcumsum_2"
  candidate_vsub_4 : 128≤b "candidate_vsub_4"
  candidate_vto_copy_9 : 32768≤b "candidate_vto_copy_9"
  candidate_vcumsum_3 : 32768≤b "candidate_vcumsum_3"
  candidate_vsub_5 : 32768≤b "candidate_vsub_5"
  candidate_vadd_3 : 32768≤b "candidate_vadd_3"
  candidate_vwhere_4 : 32768≤b "candidate_vwhere_4"
  candidate_vwhere_5 : 32768≤b "candidate_vwhere_5"
  candidate_vwhere_6 : 67108864≤b "candidate_vwhere_6"
  candidate_vscatter_add_2 : 3803136≤b "candidate_vscatter_add_2"

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
