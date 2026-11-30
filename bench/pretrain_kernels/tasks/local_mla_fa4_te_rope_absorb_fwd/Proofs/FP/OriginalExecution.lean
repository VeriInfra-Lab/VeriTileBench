import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalConcatRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalDotReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalLogitRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalValueRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf witnessRest nan16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open BufferBounds (bounds)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000

private abbrev surface := Kernels.original.surfaceBody
private abbrev backend (rest : Algebra Word) := ProjectionRun.backend (withKeyWidth rest)

private theorem keep {M : Algebra Word} {s t : State Word} {r : RegionName}
    {code : List ComputeStmt} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M bounds code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word := by
  intro i hi
  exact (preserved M r i code readonly s t ran.ran).trans (data i hi)

private theorem concatenate {M : Algebra Word} {s t u : State Word} (offset span : Nat)
    (initial : Trace M bounds (surface.take offset) s t)
    (tail : Trace M bounds ((surface.drop offset).take span) t u) :
    Trace M bounds (surface.take (offset + span)) s u := by
  exact (List.take_add (l := surface) (i := offset) (j := span)).symm ▸ initial.concat tail

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) bounds surface s t ∧ t.mem "out" 0 = bf nan16 := by
  let profile := AngleWords.profile (withKeyWidth rest)
  let M := witnessRest profile
  obtain ⟨a, prefixRun, ports⟩ := OriginalConcatRun.execute rest s input
  obtain ⟨b, dot, first⟩ := OriginalDotReadback.execute M a ports.query ports.key
  obtain ⟨c, logits, nan⟩ := OriginalLogitRun.execute profile b first
    (keep dot (by decide +kernel) ports.projected.mask)
  obtain ⟨t, outputRun, written⟩ := OriginalValueRun.execute M c (nan 0 (by decide))
    (keep (dot.concat logits) (by decide +kernel) ports.projected.keyValue)
    (keep (dot.concat logits) (by decide +kernel) ports.projected.outputWeight)
  have ante := concatenate 352 4 prefixRun dot
  have attention := concatenate 356 26 ante logits
  have finish := concatenate 382 21 attention outputRun
  have complete : surface.take 403 = surface := List.take_of_length_le (by decide +kernel)
  exact ⟨t, complete ▸ finish, written⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalExecution
