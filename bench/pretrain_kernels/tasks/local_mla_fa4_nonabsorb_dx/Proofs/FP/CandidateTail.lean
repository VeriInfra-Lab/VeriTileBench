import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateRmsProof
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateTail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp sixteen16 one16 sixteen32 inverse16 queryWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_nonabsorb_dx
open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (machine)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 20000000

private abbrev body := local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate.surfaceBody
private abbrev limits := local_mla_fa4_te_rope_nonabsorb_dx.BufferBounds.bounds
private abbrev slice (start count : Nat) := (body.drop start).take count

private theorem stitch {M : Algebra Word} {s a t : State Word} (start head tail : Nat)
    (first : Trace M limits (slice start head) s a)
    (last : Trace M limits (slice (start + head) tail) a t) :
    Trace M limits (slice start (head + tail)) s t := by
  apply pin (first.concat last)
  simp only [slice, ← List.drop_drop, ← List.take_add]

structure Saved (s : State Word) : Prop where
  keyProjection : MemoryAs s "candidate_vto_copy_3" 163840
    (fun i => bf (if i / 512 < 256 ∧ i % 512 = 0 then sixteen16 else plus16))
  queryProjection : MemoryAs s "candidate_vto_copy" 131072
    (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)
  queryHeads : MemoryAs s "candidate_vto_copy_2" 393216
    (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  queryRaw : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => fp sixteen32)
  queryInverse : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16)

theorem execute (rest : Algebra Word) (s : State Word)
    (key : ZeroMemory s "candidate_vcat_6" 81920)
    (query : ZeroMemory s "candidate_vcat_5" 393216)
    (saved : Saved s) :
    ∃ t, Trace (machine rest) limits (slice 753 104) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, ra, k⟩ := CandidateMatrix.InputFromKey.execute rest s key saved.keyProjection
  obtain ⟨b, rb, q⟩ := CandidateMatrix.QueryHead.execute rest a
    (zero_keep ra (by decide +kernel) query) (keep ra (by decide +kernel) saved.queryHeads)
  have both := stitch 753 8 8 ra rb
  obtain ⟨c, rc, normalized⟩ := CandidateRmsProof.query rest b
    (keep both (by decide +kernel) saved.queryGain)
    (keep both (by decide +kernel) saved.queryRaw)
    (keep both (by decide +kernel) saved.queryInverse) q
  have zero : ZeroMemory c "candidate_vto_copy_43" 65536 := fun i hi =>
    ⟨Bool.false,normalized i hi⟩
  obtain ⟨d, rd, queryOut⟩ := CandidateMatrix.InputFromQuery.execute rest c zero
    (keep (both.concat rc) (by decide +kernel) saved.queryProjection)
  have toNorm := stitch 753 16 71 both rc
  have toOutput := stitch 753 87 8 toNorm rd
  have kD := keep (stitch 761 79 8 (stitch 761 8 71 rb rc) rd) (by decide +kernel) k
  obtain ⟨t, rt, observed⟩ := CandidateOutput.execute rest d (kD 0 (by decide)) (queryOut 0 (by decide))
  have last : body.drop 848 = slice 848 9 := rfl
  exact ⟨t, stitch 753 95 9 toOutput (pin rt last), observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateTail
