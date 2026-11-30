import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalTailBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original59OutputCopy
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original60OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original61OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original62OutputCopy
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

attribute [local irreducible] runOriginal59 model ComputeKernel.surfaceBody in
private theorem tail_step_59_at (rest : Algebra Word) (b : RegionName → Nat) (fit : OriginalTailFits b)
    (s : State Word) (width : Nat) (fits : width ≤ 262144)
    (mem_vsoftmax : MemoryAs s "vsoftmax" 262144 (fun _=>fp nan32))
    : ∃ s59, Trace (model (witnessRest rest)) b (widthOriginal59 width).surfaceBody s s59 ∧
      MemoryAs s59 "vto_copy_21" width (fun _=>bf nan16) ∧
      (∀ (x : RegionName) (off : Nat), x≠"vto_copy_21" ∨ width≤off → s59.mem x off=s.mem x off) := by
  let primitive := witnessRest rest
  let pack := runOriginal59 primitive width s
  exact ⟨pack.val, ⟨pack.property, safeOriginal59 primitive width s b (fit "vsoftmax" 262144 (by decide)) fits (fits.trans (fit "vto_copy_21" 262144 (by decide)))⟩, stageWordsOriginal59 primitive width s fits mem_vsoftmax, frameOriginal59 primitive width s⟩

#axiomsClean tail_step_59_at

attribute [local irreducible] runOriginal62 model ComputeKernel.surfaceBody in
private theorem tail_step_62_at (rest : Algebra Word) (b : RegionName → Nat) (fit : OriginalTailFits b)
    (s61 : State Word) (width : Nat) (fits : width ≤ 131072) (positive : 0 < width)
    (words61 : s61.mem "vmm_4" 0=bf nan16)
    : ∃ s62, Trace (model (witnessRest rest)) b (widthOriginal62 width).surfaceBody s61 s62 ∧
      s62.mem "out" 0 = bf nan16 := by
  let primitive := witnessRest rest
  let pack := runOriginal62 primitive width s61
  exact ⟨pack.val, ⟨pack.property, safeOriginal62 primitive width s61 b (fit "vmm_4" 131072 (by decide)) fits (fits.trans (fit "out" 131072 (by decide)))⟩, stageWordsOriginal62 primitive width s61 positive words61⟩

#axiomsClean tail_step_62_at

theorem original_chunk6_with_tail_bounds (rest : Algebra Word) (b : RegionName→Nat) (fit : OriginalTailFits b) (s : State Word)
    (mem_vmm_3 : MemoryAs s "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (mem_vsoftmax : MemoryAs s "vsoftmax" 262144 (fun _=>fp nan32))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, Trace (model (witnessRest rest)) b
      (original59.surfaceBody ++
      original60.surfaceBody ++
      original61.surfaceBody ++
      original62.surfaceBody) s t ∧
      t.mem "out" 0 = bf nan16 := by
  let primitive := witnessRest rest
  obtain ⟨s59, trace59, words59, frame59⟩ :=
    tail_step_59_at rest b fit s 262144 (Nat.le_refl _) mem_vsoftmax
  rw [widthOriginal59_exact] at trace59
  have keep_vmm_3_59 : MemoryAs s59 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame59 (by decide) mem_vmm_3
  have keep_vto_copy_6_59 : MemoryAs s59 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame59 (by decide) mem_vto_copy_6
  obtain ⟨s60, trace60, frame60, words60⟩ := runOutputOriginal60 primitive b s59 words59 keep_vmm_3_59 (fit "vto_copy_21" 262144 (by decide)) (fit "vmm_3" 524288 (by decide)) (fit "vbmm_1" 262144 (by decide))
  have keep_vto_copy_6_60 : MemoryAs s60 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame60 (by decide) keep_vto_copy_6_59
  obtain ⟨s61, trace61, frame61, words61⟩ := runOutputOriginal61 primitive b s60 words60 keep_vto_copy_6_60 (fit "vbmm_1" 262144 (by decide)) (fit "vto_copy_6" 524288 (by decide)) (fit "vmm_4" 131072 (by decide))
  obtain ⟨s62, trace62, words62⟩ :=
    tail_step_62_at rest b fit s61 131072 (Nat.le_refl _) (by decide) words61
  rw [widthOriginal62_exact] at trace62
  exact ⟨s62,trace59.concat (trace60.concat (trace61.concat (trace62))),words62⟩

theorem original_chunk6 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_vmm_3 : MemoryAs s "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (mem_vsoftmax : MemoryAs s "vsoftmax" 262144 (fun _=>fp nan32))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, Trace (model (witnessRest rest)) b
      (original59.surfaceBody ++
      original60.surfaceBody ++
      original61.surfaceBody ++
      original62.surfaceBody) s t ∧
      t.mem "out" 0 = bf nan16 :=
  original_chunk6_with_tail_bounds rest b (original_tail_fits fit) s
    mem_vmm_3 mem_vsoftmax mem_vto_copy_6

#axiomsClean original_chunk6_with_tail_bounds
#axiomsClean original_chunk6

end
end VeriTile.Triton.FP.NonAbsorbWideScore
