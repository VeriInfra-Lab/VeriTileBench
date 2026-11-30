import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateGradients
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateSaved
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateRotationRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateRmsRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateMatrix.HeadValues
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateMatrix.HeadKeys
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateMatrix.InputFromKey
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateMatrix.QueryHead
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateMatrix.InputFromQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryAdjoint.HeadSum
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryAdjoint.Join
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryAdjoint.KeyPack
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf MemoryAs)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_nonabsorb_fwd
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open RotaryMachine (machine configured)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 24000000

private abbrev body := local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate.surfaceBody
private abbrev caps := local_mla_fa4_te_rope_nonabsorb_dx.BufferBounds.bounds
private abbrev slice (offset count : Nat) := (body.drop offset).take count

private theorem stitch {M : Algebra Word} {s a t : State Word} (offset first last : Nat)
    (initial : Trace M caps (slice offset first) s a)
    (ending : Trace M caps (slice (offset + first) last) a t) :
    Trace M caps (slice offset (first + last)) s t := by
  apply pin (initial.concat ending)
  simp only [slice, ← List.drop_drop, ← List.take_add]

private theorem zeros {s : State Word} {r : RegionName} {n : Nat}
    (words : MemoryAs s r n (fun _ => bf plus16)) : ZeroMemory s r n :=
  fun i live => ⟨Bool.false, words i live⟩

attribute [local irreducible] local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate in
private theorem reduce_heads (rest : Algebra Word) (s : State Word) (grads : CandidateGradients.Joined s)
    (weights : CandidateMatrix.HeadValues.Coefficients s) :
    ∃ t, Trace (machine rest) caps (slice 578 24) s t ∧
      MemoryAs t "candidate_vsum_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vselect_backward" 65536 (fun _ => bf plus16) := by
  obtain ⟨a, rowSum, keySum⟩ := RotaryAdjoint.Stage578.execute_zero rest s grads.keys
  obtain ⟨b, valuesDot, values⟩ := CandidateMatrix.HeadValues.execute rest a
    (zeros (keep rowSum (by decide +kernel) grads.values)) (keep rowSum (by decide +kernel) weights)
  have firstDot := stitch 578 6 4 rowSum valuesDot
  obtain ⟨c, keysDot, keys⟩ := CandidateMatrix.HeadKeys.execute rest b
    (zeros (keep firstDot (by decide +kernel) grads.keys)) (keep firstDot (by decide +kernel) weights)
  have both := stitch 578 10 4 firstDot keysDot
  obtain ⟨d, join, combined⟩ := RotaryAdjoint.Stage592.execute_positive rest c
    (keep keysDot (by decide +kernel) values) keys
  have summed := stitch 578 14 5 both join
  obtain ⟨t, choose, latent⟩ := RotaryAdjoint.Stage597.execute_positive rest d combined
  have tail := stitch 584 4 4 valuesDot keysDot
  have tail := stitch 584 8 5 tail join
  have tail := stitch 584 13 5 tail choose
  exact ⟨t, stitch 578 19 5 summed choose, keep tail (by decide +kernel) keySum, latent⟩

attribute [local irreducible] local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate in
private theorem final (rest : Algebra Word) (s : State Word)
    (key : MemoryAs s "candidate_vmm_5" 131072 (fun _ => bf plus16))
    (query : MemoryAs s "candidate_vmm_7" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) caps (body.drop 848) s t ∧ t.mem "out" 0 = bf plus16 := by
  exact CandidateOutput.execute rest s (key 0 (by decide)) (query 0 (by decide))

attribute [local irreducible] local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : CandidateProjection.Inputs s)
    (upstream : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) caps body s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, gradients, panels⟩ := CandidateGradients.execute (configured rest) s input upstream
  have savedA := CandidateSaved.read rest s a input gradients
  have anglesA := CandidateTrigonometry.read (configured rest) s a gradients
  obtain ⟨b, heads, keySum, latent⟩ := reduce_heads rest a panels savedA.keyHeads
  have anglesB := CandidateRotationRun.keep_coefficients heads anglesA
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨c, rotate, keyRot, queryRot⟩ := CandidateRotationRun.execute rest b keySum
    (keep heads (by decide +kernel) panels.queries) anglesB
  have throughRot := stitch 578 24 75 heads rotate
  have savedC := CandidateSaved.keep_saved throughRot savedA
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have latentC := keep rotate (by decide +kernel) latent
  obtain ⟨d, keyNorm, normalizedKey⟩ := CandidateRmsRun.key rest c savedC latentC
  obtain ⟨e, pack, keyPacked⟩ := RotaryAdjoint.Stage748.execute rest d (zeros normalizedKey)
    (zero_keep keyNorm (by decide +kernel) keyRot)
  have throughKeyPack := stitch 677 71 5 keyNorm pack
  obtain ⟨f, keyDot, keyOut⟩ := CandidateMatrix.InputFromKey.execute rest e keyPacked
    (keep throughKeyPack (by decide +kernel) savedC.keyProjection)
  have throughKey := stitch 677 76 8 throughKeyPack keyDot
  obtain ⟨g, queryDot, projectedQuery⟩ := CandidateMatrix.QueryHead.execute rest f
    (zero_keep throughKey (by decide +kernel) queryRot)
    (keep throughKey (by decide +kernel) savedC.queryHeads)
  have intoQuery := stitch 677 84 8 throughKey queryDot
  have savedG := CandidateSaved.keep_saved intoQuery savedC
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨h, queryNorm, normalizedQuery⟩ := CandidateRmsRun.query rest g savedG projectedQuery
  obtain ⟨i, inputDot, queryOut⟩ := CandidateMatrix.InputFromQuery.execute rest h (zeros normalizedQuery)
    (keep queryNorm (by decide +kernel) savedG.queryProjection)
  have queryTail := stitch 761 8 71 queryDot queryNorm
  have queryTail := stitch 761 79 8 queryTail inputDot
  obtain ⟨t, output, first⟩ := final rest i (keep queryTail (by decide +kernel) keyOut) queryOut
  have r0 := concatenate_prefix (body := body) (offset := 578) (count := 99) gradients throughRot
  have r1 := concatenate_prefix (body := body) (offset := 677) (count := 84) r0 throughKey
  have r2 := concatenate_prefix (body := body) (offset := 761) (count := 87) r1 queryTail
  exact ⟨t, concatenate_tail (body := body) (offset := 848) r2 output, first⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateExecution
