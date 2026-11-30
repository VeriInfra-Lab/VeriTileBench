import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OutputStage83

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.OutputStore

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (model bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

attribute [local irreducible] OutputStage83.evaluate in
theorem execute (rest : Algebra Word) (rows : Nat) (s : State Word) (limits : RegionName → Nat)
    (bounded : 131072 ≤ limits "candidate_vmm_7") (fits : rows ≤ 131072)
    (out : rows ≤ limits "out") (present : 0 < rows) (value : s.mem "candidate_vmm_7" 0 = bf plus16) :
    ∃ t, Trace (model rest) limits (OutputStage83.code rows).surfaceBody s t ∧
      t.mem "out" 0 = bf plus16 := by
  let t := OutputStage83.evaluate rest rows s
  exact ⟨t.val, ⟨t.property, OutputStage83.safe rest rows s limits bounded fits out⟩,
    OutputStage83.words rest rows s value present⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.OutputStore
