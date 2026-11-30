import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalCastStages0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalCastStages1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalCastStages2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalCastStages3

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem original_chunk1 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_vadd : MemoryAs s "vadd" 256 (fun i => fp one32))
    (mem_vadd_1 : MemoryAs s "vadd_1" 256 (fun i => fp one32))
    (mem_vmul_2 : MemoryAs s "vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (mem_vmul_3 : MemoryAs s "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (mem_vmul_5 : MemoryAs s "vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (mem_vmul_6 : MemoryAs s "vmul_6" 1048576 (fun i => fp zero32))
    (mem_vto_copy : MemoryAs s "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16))) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (original10.surfaceBody ++
      (original11.surfaceBody ++
      (original12.surfaceBody ++
      (original13.surfaceBody ++
      (original14.surfaceBody ++
      (original15.surfaceBody ++
      (original16.surfaceBody ++
      (original17.surfaceBody)))))))) s t ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs t "vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs t "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs t "vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  obtain ⟨s10,trace10,words10,keep_input0_10,keep_vadd_1_10,keep_vmul_2_10,keep_vmul_3_10,keep_vmul_5_10,keep_vmul_6_10,keep_vto_copy_10⟩ :=
    original_cast_step_10 primitive b (fit "vadd" 256 (by decide)) (fit "vto_copy_1" 256 (by decide)) s mem_input0 mem_vadd mem_vadd_1 mem_vmul_2 mem_vmul_3 mem_vmul_5 mem_vmul_6 mem_vto_copy
  obtain ⟨s11,trace11,words11,keep_input0_11,keep_vadd_1_11,keep_vmul_3_11,keep_vmul_5_11,keep_vmul_6_11,keep_vto_copy_11,keep_vto_copy_1_11⟩ :=
    original_cast_step_11 stageModel b (fit "vmul_2" 524288 (by decide)) (fit "vto_copy_2" 524288 (by decide)) s10 words10 keep_input0_10 keep_vadd_1_10 keep_vmul_2_10 keep_vmul_3_10 keep_vmul_5_10 keep_vmul_6_10 keep_vto_copy_10
  obtain ⟨s12,trace12,words12,keep_input0_12,keep_vadd_1_12,keep_vmul_5_12,keep_vmul_6_12,keep_vto_copy_12,keep_vto_copy_1_12,keep_vto_copy_2_12⟩ :=
    original_cast_step_12 primitive b (fit "vmul_3" 163840 (by decide)) (fit "vto_copy_3" 163840 (by decide)) s11 words11 keep_input0_11 keep_vadd_1_11 keep_vmul_3_11 keep_vmul_5_11 keep_vmul_6_11 keep_vto_copy_11 keep_vto_copy_1_11
  obtain ⟨s13,trace13,words13,keep_input0_13,keep_vmul_5_13,keep_vmul_6_13,keep_vto_copy_13,keep_vto_copy_1_13,keep_vto_copy_2_13,keep_vto_copy_3_13⟩ :=
    original_cast_step_13 primitive b (fit "vadd_1" 256 (by decide)) (fit "vto_copy_4" 256 (by decide)) s12 words12 keep_input0_12 keep_vadd_1_12 keep_vmul_5_12 keep_vmul_6_12 keep_vto_copy_12 keep_vto_copy_1_12 keep_vto_copy_2_12
  obtain ⟨s14,trace14,words14,keep_input0_14,keep_vmul_6_14,keep_vto_copy_14,keep_vto_copy_1_14,keep_vto_copy_2_14,keep_vto_copy_3_14,keep_vto_copy_4_14⟩ :=
    original_cast_step_14 stageModel b (fit "vmul_5" 917504 (by decide)) (fit "vto_copy_5" 917504 (by decide)) s13 words13 keep_input0_13 keep_vmul_5_13 keep_vmul_6_13 keep_vto_copy_13 keep_vto_copy_1_13 keep_vto_copy_2_13 keep_vto_copy_3_13
  obtain ⟨s15,trace15,words15,keep_input0_15,keep_vto_copy_15,keep_vto_copy_1_15,keep_vto_copy_2_15,keep_vto_copy_3_15,keep_vto_copy_4_15,keep_vto_copy_5_15⟩ :=
    original_cast_step_15 stageModel b (fit "vmul_6" 1048576 (by decide)) (fit "vto_copy_6" 1048576 (by decide)) s14 words14 keep_input0_14 keep_vmul_6_14 keep_vto_copy_14 keep_vto_copy_1_14 keep_vto_copy_2_14 keep_vto_copy_3_14 keep_vto_copy_4_14
  obtain ⟨s16,trace16,words16,keep_input0_16,keep_vto_copy_16,keep_vto_copy_1_16,keep_vto_copy_2_16,keep_vto_copy_3_16,keep_vto_copy_4_16,keep_vto_copy_5_16,keep_vto_copy_6_16⟩ :=
    original_cast_step_16 primitive b fit s15 words15 keep_input0_15 keep_vto_copy_15 keep_vto_copy_1_15 keep_vto_copy_2_15 keep_vto_copy_3_15 keep_vto_copy_4_15 keep_vto_copy_5_15
  obtain ⟨s17,trace17,words17,keep_input0_17,keep_vto_copy_17,keep_vto_copy_1_17,keep_vto_copy_2_17,keep_vto_copy_3_17,keep_vto_copy_4_17,keep_vto_copy_5_17,keep_vto_copy_6_17⟩ :=
    original_cast_step_17 primitive b fit s16 words16 keep_input0_16 keep_vto_copy_16 keep_vto_copy_1_16 keep_vto_copy_2_16 keep_vto_copy_3_16 keep_vto_copy_4_16 keep_vto_copy_5_16 keep_vto_copy_6_16
  exact ⟨s17,trace10.concat (trace11.concat (trace12.concat (trace13.concat (trace14.concat (trace15.concat (trace16.concat (trace17))))))),keep_input0_17,words17,keep_vto_copy_17,keep_vto_copy_1_17,keep_vto_copy_2_17,keep_vto_copy_3_17,keep_vto_copy_4_17,keep_vto_copy_5_17,keep_vto_copy_6_17⟩

#axiomsClean original_chunk1

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
