import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateFirstPass
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateHeadReduce
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.RotaryAdjoint.KeyJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.KeyNormalizeSource.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateWrite

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp one16 sixteen32 sixteen16 inverse16 queryWord keyWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs Prepared)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (machine)
open local_mla_fa4_nonabsorb_wgrad.CandidateForward (Probability)

noncomputable section
set_option maxRecDepth 46000
set_option maxHeartbeats 29000000
attribute [local irreducible] relabel

abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
abbrev slice (start len : Nat) := (body.drop start).take len

structure Saved (s : State Word) : Prop where
  projected : Prepared "candidate_" s
  queryRaw : MemoryAs s "candidate_vto_copy_16" 65536 (fun _ => fp sixteen32)
  keyRaw : MemoryAs s "candidate_vto_copy_18" 65536 (fun _ => fp sixteen32)
  queryInverse : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16)
  keyInverse : MemoryAs s "candidate_vrsqrt_1" 256 (fun _ => fp inverse16)

private theorem zeros {s : State Word} {r : RegionName} {n : Nat}
    (data : Zero16 s r n) : ZeroMemory s r n := fun i hi => ⟨Bool.false, data i hi⟩

attribute [local irreducible] Kernels.candidate in
theorem finish (rest : Algebra Word) (s : State Word) (placed : CandidatePlacement.Placed s)
    (earlier : CandidateEarlier.Result s) (saved : Saved s) :
    ∃ t, Trace (machine rest) caps (slice 493 349) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, ra, rkey, lkey, query⟩ := CandidateHeadReduce.execute rest s placed earlier saved.projected.keyHeads
  obtain ⟨b, rb, krot, qrot⟩ := CandidateRotation.execute rest a rkey query
  have front := next 493 64 105 ra rb
  let names := KeyNormalizeSource.names
  obtain ⟨c, norm, normal⟩ := CandidateRmsProof.key rest (relabel names.symm b)
    (source_memory (names := names) (by decide +kernel) (keep front (by decide +kernel) saved.projected.keyGain))
    (source_memory (names := names) (by decide +kernel) (keep front (by decide +kernel) saved.keyRaw))
    (source_memory (names := names) (by decide +kernel) (keep front (by decide +kernel) saved.keyInverse))
    (source_memory (names := names) (by decide +kernel) (keep rb (by decide +kernel) lkey))
  let d := relabel names c
  have rd := KeyNormalizeSource.Block.transport (machine rest) b c norm
  have latent : ZeroMemory d "candidate_vto_copy_33" 65536 :=
    zeros (target_memory (names := names) (by decide +kernel) normal)
  obtain ⟨e, re, key⟩ := RotaryAdjoint.Stage733.execute rest d latent (zero_keep rd (by decide +kernel) krot)
  have front := next 493 169 71 front rd
  have front := next 493 240 5 front re
  have query := zero_keep (rd.concat re) (by decide +kernel) qrot
  let tail := CandidateTailSource.names
  have writeInputs : CandidateTail.Saved (relabel tail.symm e) :=
    ⟨source_memory (names := tail) (by decide +kernel) (keep front (by decide +kernel) saved.projected.keyProjection),
     source_memory (names := tail) (by decide +kernel) (keep front (by decide +kernel) saved.projected.queryProjection),
     source_memory (names := tail) (by decide +kernel) (keep front (by decide +kernel) saved.projected.queryGain),
     source_memory (names := tail) (by decide +kernel) (keep front (by decide +kernel) saved.projected.queryHeads),
     source_memory (names := tail) (by decide +kernel) (keep front (by decide +kernel) saved.queryRaw),
     source_memory (names := tail) (by decide +kernel) (keep front (by decide +kernel) saved.queryInverse)⟩
  obtain ⟨t, rt, word⟩ := CandidateWrite.execute rest e key query writeInputs
  exact ⟨t, next 493 245 104 front rt, word⟩

private theorem whole_source : body.take 842 = body := rfl

private theorem from_first {s : State Word} {source target : RegionName} {n : Nat} {values : Nat → Cell Word}
    (maps : CandidateFirstSource.names.regions source = target)
    (read : MemoryAs (relabel CandidateFirstSource.names.symm s) source n values) :
    MemoryAs s target n values := by
  have transported := target_memory (names := CandidateFirstSource.names) maps read
  rw [relabel_inverse] at transported
  exact transported

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : Zero16 s "input1" 131072) :
    ∃ t, Trace (machine rest) caps body s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, ra, laterValue, laterKey, laterGradient, probs, p⟩ := CandidateFirstPass.execute rest s input gradient
  obtain ⟨b, rb, placed⟩ := CandidatePlacement.execute rest a laterValue laterKey
    (from_first (target := "candidate_vto_copy_24") (by decide +kernel) probs.secondKey) laterGradient
  have old : Probability a "candidate_vsoftmax" :=
    from_first (target := "candidate_vsoftmax") (by decide +kernel) probs.earlier
  have earlyInput : CandidateEarlier.Before b :=
    ⟨keep rb (by decide +kernel) old,
      keep rb (by decide +kernel) (from_first (target := "candidate_vto_copy_22") (by decide +kernel) probs.earlierWeights),
      keep rb (by decide +kernel) (from_first (target := "candidate_vto_copy_20") (by decide +kernel) probs.firstQuery),
      keep rb (by decide +kernel) (from_first (target := "candidate_vto_copy_21") (by decide +kernel) probs.firstKey),
      keep rb (by decide +kernel) (from_first (target := "candidate_vbmm_1") (by decide +kernel) probs.values),
      keep rb (by decide +kernel) (from_first (target := "candidate_vmm_4") (by decide +kernel) probs.upstream)⟩
  obtain ⟨c, rc, earlier⟩ := CandidateEarlier.execute rest b earlyInput
  have prior := next 423 29 41 rb rc
  have data : Saved c :=
    ⟨⟨keep prior (by decide +kernel) p.input,
       keep prior (by decide +kernel) p.queryProjection,
       keep prior (by decide +kernel) p.queryGain,
       keep prior (by decide +kernel) p.queryHeads,
       keep prior (by decide +kernel) p.keyProjection,
       keep prior (by decide +kernel) p.keyGain,
       keep prior (by decide +kernel) p.keyHeads,
       keep prior (by decide +kernel) p.outputWeight⟩,
     keep prior (by decide +kernel) (from_first (target := "candidate_vto_copy_16") (by decide +kernel) probs.queryRaw),
     keep prior (by decide +kernel) (from_first (target := "candidate_vto_copy_18") (by decide +kernel) probs.keyRaw),
     keep prior (by decide +kernel) (from_first (target := "candidate_vrsqrt") (by decide +kernel) probs.queryInverse),
     keep prior (by decide +kernel) (from_first (target := "candidate_vrsqrt_1") (by decide +kernel) probs.keyInverse)⟩
  have placedC : CandidatePlacement.Placed c :=
    ⟨keep rc (by decide +kernel) placed.values, keep rc (by decide +kernel) placed.keys,
      keep rc (by decide +kernel) placed.queries⟩
  obtain ⟨t, last, word⟩ := finish rest c placedC earlier data
  have tail := next 423 70 349 prior last
  have actual := concatenate_prefix (body := body) (offset := 423) (count := 419) ra tail
  exact ⟨t, whole_source ▸ actual, word⟩

#axiomsClean finish
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateExecution
