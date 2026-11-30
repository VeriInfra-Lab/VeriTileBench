import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.CandidateTailSource.Final
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.FinalGather
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.Slice1416
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.CandidateProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.FinalOutput

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)
open local_mla_fa4_te_rope_cp_absorb_fwd.SortPublish (sortedIndices indices)
open local_mla_fa4_te_rope_cp_absorb_fwd.Matrix.Slice1416
open CandidateTailSource (names limits slice targetBody)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 18500000
attribute [local irreducible] relabel

def JoinedHeads (s : State Word) : Prop :=
  ∀ i : Fin 1024, s.mem "candidate_vcat_18" i.val = bf plus16

private theorem renamed_read (s : State Word) (old new : RegionName) (i : Nat)
    (same : names.regions old = new) :
    (relabel names.symm s).mem old i = s.mem new i := by
  have inverse : names.symm.regions new = old := by
    change names.regions.symm new = old
    rw [← same, Equiv.symm_apply_apply]
  exact inverse ▸ relabel_mem names.symm s new i

theorem execute (M : Algebra Word) (s : State Word) (head : JoinedHeads s)
    (weight : CandidateProjection.OutputWeights s) (order : sortedIndices s) :
    ∃ t, Trace (model M) limits (slice targetBody 1132 17) s t ∧ t.mem "out" 0 = bf plus16 := by
  let a := relabel names.symm s
  have headsA : At1416.JoinedHeads Bool.false a := fun i =>
    (renamed_read s (At1416.headRegion Bool.false) "candidate_vcat_18" i.val
      (by decide +kernel)).trans (head i)
  have weightsA : MemoryAs a "candidate_vto_copy_6" 524288 (fun _ => bf plus16) := fun i hi =>
    (renamed_read s "candidate_vto_copy_6" "candidate_vto_copy_6" i
      (by decide +kernel)).trans (weight i hi)
  have orderA : sortedIndices a := fun i =>
    (renamed_read s indices indices i.val (by decide +kernel)).trans (order i)
  obtain ⟨b, rb, value⟩ := At1416.execute_zero M Bool.false a headsA weightsA
  have orderB : sortedIndices b := fun i =>
    (preserved (model M) indices i.val _ (by decide +kernel) a b rb.ran).trans (orderA i)
  obtain ⟨t, rt, out⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.FinalGather.execute M Bool.false b value orderB
  have source := next 1416 8 9 rb rt
  have run := CandidateTailSource.Final.transport (model M) s t source
  have fixed : names.symm.regions "out" = "out" := by decide +kernel
  exact ⟨relabel names t, run, (fixed ▸ relabel_mem names t "out" 0).trans out⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.FinalOutput
