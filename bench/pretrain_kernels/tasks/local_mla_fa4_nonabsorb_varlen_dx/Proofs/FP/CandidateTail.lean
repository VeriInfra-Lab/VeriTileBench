import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateSaved
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateTailDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateHeadSumSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateRotaryAdjointSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateKeyRmsSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateQueryTailSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.AdjointMatrix.HeadValues
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.AdjointMatrix.HeadKeys
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.AdjointMatrix.InputFromKey
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidatePointwise.CombineLatent
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidatePointwise.TakeLatent
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.RotaryAdjoint.PackKey
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.RotaryAdjoint.HeadSum

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateTail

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
    local_mla_fa4_nonabsorb_varlen_wgrad.CandidateActivation.machine (segmentConfiguration rest) = machine rest := by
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
  let n := CandidateHeadSumSource.names
  let cfg := segmentConfiguration rest
  obtain ⟨u, dst, cells⟩ := local_mla_fa4_absorb_varlen_dx.RotaryAdjoint.Stage941.execute_zero rest
    (relabel n.symm s) (source_memory (names := n) (by decide +kernel) tiles.key)
  let a := relabel n u
  have step730 := CandidateHeadSumSource.Slice.execute (machine rest) s u dst
  have sumCell := target_memory (names := n)
    (by decide +kernel : n.regions "candidate_vsum_4" = "candidate_vsum_1") cells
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

attribute [local irreducible] Kernels.candidate relabel in
private theorem rotary (rest : Algebra Word) (s : State Word)
    (sums : MemoryAs s "candidate_vsum_1" 8192 (fun _ => bf plus16))
    (queries : MemoryAs s "candidate_vadd_14" 196608 (fun _ => bf plus16))
    (cosine : FiniteMemory s "candidate_vto_copy_14" 8192)
    (sine : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ∃ t, Trace (machine rest) bounds (chunk 754 105) s t ∧
      ZeroMemory t "candidate_vadd_20" 8192 ∧ ZeroMemory t "candidate_vcat_9" 196608 := by
  let n := CandidateRotaryAdjointSource.names
  obtain ⟨t, ran, key, query⟩ := CandidateTailDonor.rotary rest (relabel n.symm s)
    (zero (source_memory (names := n) (by decide +kernel) sums))
    (source_memory (names := n) (by decide +kernel) queries)
    (moved_finite (m := n.symm) (by decide +kernel) sine)
    (moved_finite (m := n.symm) (by decide +kernel) cosine)
  exact ⟨relabel n t, CandidateRotaryAdjointSource.execute (machine rest) s t ran,
    moved_zero (m := n) (by decide +kernel) key, moved_zero (m := n) (by decide +kernel) query⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem key_gradient (rest : Algebra Word) (s : State Word) (saved : CandidateSaved.Data s)
    (latent : MemoryAs s "candidate_vselect_backward" 32768 (fun _ => bf plus16))
    (rope : ZeroMemory s "candidate_vadd_20" 8192) :
    ∃ t, Trace (machine rest) bounds (chunk 859 84) s t ∧
      MemoryAs t "candidate_vmm_5" 65536 (fun _ => bf plus16) := by
  let n := CandidateKeyRmsSource.names
  have inputs : CandidateTailDonor.RmsInputs (relabel n.symm s) :=
    ⟨source_memory (names := n) (by decide +kernel) saved.kInput,
      source_memory (names := n) (by decide +kernel) saved.kNorm,
      source_memory (names := n) (by decide +kernel) saved.kGain⟩
  obtain ⟨a, rms, coeff⟩ := CandidateTailDonor.rms rest (relabel n.symm s) inputs
    (source_memory (names := n) (by decide +kernel) latent)
  let b := relabel n a
  have step859 := CandidateKeyRmsSource.execute (machine rest) s a rms
  have weights := target_memory (names := n)
    (by decide +kernel : n.regions "candidate_vto_copy_73" = "candidate_vto_copy_41") coeff
  have retained : ZeroMemory b "candidate_vadd_20" 8192 := by
    intro i live
    obtain ⟨sign, cell⟩ := rope i live
    exact ⟨sign, (preserved (machine rest) _ i _ (by decide +kernel) s b step859.ran).trans cell⟩
  obtain ⟨c, step930, joined⟩ := RotaryAdjoint.PackKey.execute rest b (zero weights) retained
  have until935 := stitch 859 71 5 step859 step930
  obtain ⟨t, step935, gradient⟩ := AdjointMatrix.InputFromKey.execute rest c joined
    (keep until935 (by decide +kernel) saved.kWeight)
  exact ⟨t, stitch 859 76 8 until935 step935, gradient⟩

private theorem last_slice : chunk 943 96 = body.drop 943 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem finish (rest : Algebra Word) (s : State Word) (saved : CandidateSaved.Data s)
    (keys : MemoryAs s "candidate_vmm_5" 65536 (fun _ => bf plus16))
    (queries : ZeroMemory s "candidate_vcat_9" 196608) :
    ∃ t, Trace (machine rest) bounds (body.drop 943) s t ∧ t.mem "out" 0 = bf plus16 := by
  let n := CandidateQueryTailSource.names
  have inputs : CandidateTailDonor.QueryInputs (relabel n.symm s) :=
    { queryInput := source_memory (names := n) (by decide +kernel) saved.qInput
      queryNorm := source_memory (names := n) (by decide +kernel) saved.qNorm
      queryGain := source_memory (names := n) (by decide +kernel) saved.qGain
      queryWeight := source_memory (names := n) (by decide +kernel) saved.qWeight
      queryHeads := source_memory (names := n) (by decide +kernel) saved.qHeads }
  obtain ⟨t, ran, word⟩ := CandidateTailDonor.query rest (relabel n.symm s) inputs
    (source_memory (names := n) (by decide +kernel) keys)
    (moved_zero (m := n.symm) (by decide +kernel) queries)
  have cell := relabel_mem n t "out" 0
  rw [show n.regions "out" = "out" by decide +kernel] at cell
  exact ⟨relabel n t, pin (CandidateQueryTailSource.execute (machine rest) s t ran) last_slice, cell.trans word⟩

private theorem layout : chunk 730 24 ++ (chunk 754 105 ++ (chunk 859 84 ++ body.drop 943)) =
    body.drop 730 := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (tiles : CandidateAdjoints.Result s)
    (saved : CandidateSaved.Data s) (weights : AdjointMatrix.HeadKeys.Coefficients s)
    (cosines : FiniteMemory s "candidate_vto_copy_14" 8192)
    (sines : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ∃ t, Trace (machine rest) bounds (body.drop 730) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, packed, sums, key⟩ := combine rest s tiles weights
  obtain ⟨b, rotate, kr, qr⟩ := rotary rest a sums (keep packed (by decide +kernel) tiles.query)
    (finite_keep packed (by decide +kernel) cosines) (finite_keep packed (by decide +kernel) sines)
  have until859 := packed.concat rotate
  have available := CandidateSaved.carry until859 (by decide +kernel) saved
  obtain ⟨c, grad, keys⟩ := key_gradient rest b available (keep rotate (by decide +kernel) key) kr
  have queries : ZeroMemory c "candidate_vcat_9" 196608 := by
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateTail
