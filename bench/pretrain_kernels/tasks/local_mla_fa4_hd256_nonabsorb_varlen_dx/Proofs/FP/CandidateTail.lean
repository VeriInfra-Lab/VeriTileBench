import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.RotaryResult
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.SavedKeyInputs
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateSaved
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.AdjointMatrix.HeadValues
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.AdjointMatrix.HeadKeys
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.AdjointMatrix.QueryProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.RotaryAdjoint.HeadSum
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidatePointwise.CombineLatent
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidatePointwise.TakeLatent
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.KeyInputReplay.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.QueryInputReplay.Norm
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.QueryInputReplay.Project
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.QueryInputReplay.Write
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateTail

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine profile)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (finite_keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open CandidateReverseCommon (body bounds chunk)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 23500000

abbrev segmentConfiguration (rest : Algebra Word) := withLog (profile rest)

private theorem add_and_log (rest : Algebra Word) :
    withBf16Add (withLog (withBf16Add rest)) = withLog (withBf16Add rest) := by
  unfold withBf16Add withLog
  congr 1
  funext precision dtype op lhs rhs
  cases dtype <;> cases op <;> rfl

theorem same_machine (rest : Algebra Word) :
    local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateActivation.machine (segmentConfiguration rest) = machine rest := by
  apply congrArg backend
  exact add_and_log _

private theorem adjacent (start count more : Nat) :
    chunk start count ++ chunk (start + count) more = chunk start (count + more) := by
  simp only [chunk, ← List.drop_drop, ← List.take_add]

private theorem stitch {M : Algebra Word} {s a t : State Word} (start count more : Nat)
    (head : Trace M bounds (chunk start count) s a) (tail : Trace M bounds (chunk (start + count) more) a t) :
    Trace M bounds (chunk start (count + more)) s t :=
  pin (head.concat tail) (adjacent start count more)

private theorem zero {s : State Word} {port : RegionName} {size : Nat}
    (read : MemoryAs s port size (fun _ => bf plus16)) : ZeroMemory s port size :=
  fun i live => ⟨Bool.false, read i live⟩

private theorem moved_zero {m : Renaming} {s : State Word} {old new : RegionName} {size : Nat}
    (map : m.regions old = new) (read : ZeroMemory s old size) : ZeroMemory (relabel m s) new size := by
  intro i live
  obtain ⟨sign, cell⟩ := read i live
  have same := relabel_mem m s old i
  rw [map] at same
  exact ⟨sign, same.trans cell⟩

private theorem moved_finite {m : Renaming} {s : State Word} {old new : RegionName}
    (map : m.regions old = new) (read : FiniteMemory s old 8192) : FiniteMemory (relabel m s) new 8192 := by
  intro i live
  obtain ⟨word, cell, data⟩ := read i live
  have same := relabel_mem m s old i
  rw [map] at same
  exact ⟨word, same.trans cell, data⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem combine (rest : Algebra Word) (s : State Word) (tiles : CandidateAdjoints.Result s)
    (weights : AdjointMatrix.HeadKeys.Coefficients s) :
    ∃ t, Trace (machine rest) bounds (chunk 730 24) s t ∧
      MemoryAs t "candidate_vsum_1" 8192 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vselect_backward" 32768 (fun _ => bf plus16) := by
  let cfg := segmentConfiguration rest
  obtain ⟨a, step730, sumCell⟩ := RotaryAdjoint.Stage730.execute_zero rest s tiles.key
  obtain ⟨b, step736, values⟩ := AdjointMatrix.HeadValues.execute rest a
    (zero (keep step730 (by decide +kernel) tiles.value)) (keep step730 (by decide +kernel) weights)
  have until740 := stitch 730 6 4 step730 step736
  obtain ⟨c, step740, keys⟩ := AdjointMatrix.HeadKeys.execute rest b
    (zero (keep until740 (by decide +kernel) tiles.key)) (keep until740 (by decide +kernel) weights)
  obtain ⟨d, step744, merged⟩ := CandidatePointwise.CombineLatent.execute cfg c
    (keep step740 (by decide +kernel) values) keys
  obtain ⟨t, step749, selected⟩ := CandidatePointwise.TakeLatent.execute cfg d merged
  have dense : Trace (machine rest) bounds (chunk 744 10) c t := by
    rw [← same_machine rest]
    exact stitch 744 5 5 step744 step749
  have after := stitch 736 4 14 step736 (stitch 740 4 10 step740 dense)
  exact ⟨t, stitch 730 6 18 step730 after, keep after (by decide +kernel) sumCell, selected⟩

theorem key_gradient (rest : Algebra Word) (s : State Word) (saved : CandidateSaved.Data s)
    (latent : MemoryAs s "candidate_vselect_backward" 32768 (fun _ => bf plus16)) (rope : ZeroMemory s "candidate_vadd_20" 8192) :
    ∃ t, Trace (machine rest) bounds (chunk 859 84) s t ∧ MemoryAs t "candidate_vmm_5" 65536 (fun _ => bf plus16) := by
  let n := KeyInputReplay.names
  obtain ⟨t, run, output⟩ := SavedKeyInputs.execute rest (relabel n.symm s)
    (source_memory (names := n) (by decide +kernel) saved.kInput)
    (source_memory (names := n) (by decide +kernel) saved.kNorm)
    (source_memory (names := n) (by decide +kernel) saved.kGain)
    (source_memory (names := n) (by decide +kernel) saved.kWeight)
    (source_memory (names := n) (by decide +kernel) latent) (moved_zero (m := n.symm) (by decide +kernel) rope)
  exact ⟨_, KeyInputReplay.Key.transport (machine rest) s t run, target_memory (names := n) (by decide +kernel) output⟩

theorem finish (rest : Algebra Word) (s : State Word) (saved : CandidateSaved.Data s)
    (keys : MemoryAs s "candidate_vmm_5" 65536 (fun _ => bf plus16)) (queries : ZeroMemory s "candidate_vcat_9" 262144) :
    ∃ t, Trace (machine rest) bounds (body.drop 943) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, dot, head⟩ := AdjointMatrix.QueryProjection.execute rest s queries saved.qHeads
  let n := QueryInputReplay.names
  let x := relabel n.symm a
  have inputs : local_mla_fa4_nonabsorb_varlen_dx.CandidateTailDonor.RmsInputs x := ⟨
    source_memory (names := n) (by decide +kernel) (keep dot (by decide +kernel) saved.qInput),
    source_memory (names := n) (by decide +kernel) (keep dot (by decide +kernel) saved.qNorm),
    source_memory (names := n) (by decide +kernel) (keep dot (by decide +kernel) saved.qGain)⟩
  have weight : MemoryAs x "candidate_vto_copy" 131072 (fun i => bf (if i % 512 = 0 then VeriTile.Triton.FP.NonAbsorbWideScore.sixteen16 else plus16)) :=
    source_memory (names := n) (by decide +kernel) (keep dot (by decide +kernel) saved.qWeight)
  have key : MemoryAs x "candidate_vmm_11" 65536 (fun _ => bf plus16) :=
    source_memory (names := n) (by decide +kernel) (keep dot (by decide +kernel) keys)
  obtain ⟨b, rms, norm⟩ := local_mla_fa4_nonabsorb_varlen_dx.CandidateTailDonor.rms rest x inputs (source_memory (names := n) (by decide +kernel) head)
  obtain ⟨c, mat, qgrad⟩ := local_mla_fa4_absorb_varlen_dx.AdjointMatrix.InputFromQuery.execute rest b (zero norm) (keep rms (by decide +kernel) weight)
  obtain ⟨e, add, joined⟩ := local_mla_fa4_absorb_varlen_dx.RotaryAdjoint.Stage1236.execute rest c
    (keep (rms.concat mat) (by decide +kernel) key) qgrad
  obtain ⟨t, store, output⟩ := local_mla_fa4_absorb_varlen_dx.RotaryAdjoint.Stage1241.execute rest e joined
  open QueryInputReplay in
    have checked := transfer (machine rest) _ _ a t (join Norm.correspondence (join Project.correspondence Write.correspondence))
      (FP.AbsorbCandidateBounds.append (Norm.bounded _) (FP.AbsorbCandidateBounds.append (Project.bounded _) (Write.bounded _)))
      (pin (rms.concat (mat.concat (add.concat store))) (by rfl))
    have port := relabel_mem n t "out" 0
    rw [show n.regions "out" = "out" by decide +kernel] at port
    exact ⟨_, pin (dot.concat checked) (by rfl), port.trans (output 0 (by decide))⟩

private theorem layout : chunk 730 24 ++ (chunk 754 105 ++ (chunk 859 84 ++ body.drop 943)) =
    body.drop 730 := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (tiles : CandidateAdjoints.Result s)
    (saved : CandidateSaved.Data s) (weights : AdjointMatrix.HeadKeys.Coefficients s)
    (cosines : FiniteMemory s "candidate_vto_copy_14" 8192)
    (sines : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ∃ t, Trace (machine rest) bounds (body.drop 730) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, packed, sums, key⟩ := combine rest s tiles weights
  obtain ⟨b, rotate, kr, qr⟩ := RotaryResult.rotary rest a (fun i live => ⟨Bool.false, sums i live⟩) (keep packed (by decide +kernel) tiles.query)
    (finite_keep packed (by decide +kernel) sines) (finite_keep packed (by decide +kernel) cosines)
  have until859 := packed.concat rotate
  have available := CandidateSaved.carry until859 (by decide +kernel) saved
  obtain ⟨c, grad, keys⟩ := key_gradient rest b available (keep rotate (by decide +kernel) key) kr
  have queries : ZeroMemory c "candidate_vcat_9" 262144 := by
    intro i live
    obtain ⟨sign, cell⟩ := qr i live
    exact ⟨sign, (preserved (machine rest) _ i _ (by decide +kernel) b c grad.ran).trans cell⟩
  obtain ⟨t, final, word⟩ := finish rest c (CandidateSaved.carry grad (by decide +kernel) available) keys queries
  exact ⟨t, pin (packed.concat (rotate.concat (grad.concat final))) layout, word⟩

#axiomsClean same_machine
#axiomsClean combine
#axiomsClean key_gradient
#axiomsClean finish
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateTail
