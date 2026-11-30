import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Original28MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Candidate26MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessProjectionOriginal
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessProjectionCandidate
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessQueryOriginal
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessQueryCandidate
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessKeyNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceParametersSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceProjectionSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceRotarySource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessQueryRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OriginalProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateRotaryAndAbsorption

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessFront

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open local_mla_fa4_absorb_fwd
open ProjectionPrelude (region bounds keep write_frame bind_trace)
open NormalizationWords (withKeyWidth)
open ProjectionInputs (Inputs Prepared)
open VeriTile.Triton.FP.NonAbsorbWideScore.AbsorbKeyProjection
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 17500000

abbrev arithmetic (rest : Algebra Word) := model (witnessRest (withKeyWidth rest))
private abbrev slice (xs : List ComputeStmt) (offset length : Nat) := (xs.drop offset).take length

structure Rotated (scratch : String) (s : State Word) : Prop where
  query : MemoryAs s (region scratch "vmm_1") 393216 (fun i => bf (FPWitness.queryHead (decide (i % 192 = 0))))
  queryRotation : MemoryAs s (region scratch "vcat") 131072 (fun _ => bf plus16)
  keyRotation : MemoryAs s (region scratch "vcat_1") 16384 (fun _ => bf plus16)
  keyLatent : MemoryAs s (region scratch "vto_copy_19") 131072 (fun _ => bf VeriTile.Triton.FP.NonAbsorbWideScore.queryWord)
  keyHeads : MemoryAs s (region scratch "vto_copy_5") 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then VeriTile.Triton.FP.NonAbsorbWideScore.keyWord else plus16))
  outputWeights : MemoryAs s (region scratch "vto_copy_6") 524288 (fun _ => bf plus16)

private theorem raw_key {s : State Word} {scratch : String} (packed : Prepared scratch s) :
    MemoryAs s (region scratch "vto_copy_3") 294912
      (fun i => bf (initialLatent (decide (i / 512 < 512 ∧ i % 512 = 0)))) := by
  intro i inside
  have cell := packed.keyWeight i inside
  by_cases active : i / 512 < 512 ∧ i % 512 = 0
  · simpa only [initialLatent, decide_eq_true active, if_pos active, if_true] using cell
  · simpa only [initialLatent, decide_eq_false active, if_neg active, if_false] using cell

private def projectedKeyWrites (scratch : String) : List (RegionName × Nat) :=
  [(region scratch "vmm_2", 147456)]

private abbrev candBody := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev origBody := local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody
private abbrev targetRef := local_mla_fa4_absorb_vs_nonabsorb_fwd.Kernels.original.surfaceBody
private abbrev targetCaps := BufferBounds.bounds

private theorem rotation_layout :
    slice origBody 203 35 ++ slice origBody 238 35 = slice origBody 203 70 := rfl

private theorem ref_layout :
    slice origBody 89 57 ++ (slice origBody 146 8 ++ slice origBody 154 41) = slice origBody 89 106 := rfl

private theorem cand_layout :
    slice candBody 80 57 ++ (slice candBody 137 8 ++ slice candBody 145 41) = slice candBody 80 106 := rfl

private theorem cand_rotary_layout :
    slice candBody 186 35 ++ slice candBody 221 35 = slice candBody 186 70 := rfl

theorem candidate (rest : Algebra Word) (s : State Word) (incoming : Inputs s) :
    ∃ t, Trace (arithmetic rest) bounds (candBody.take 256) s t ∧ Rotated "candidate_" t := by
  let M := witnessRest (withKeyWidth rest)
  obtain ⟨p, prefixRun, fields⟩ := WitnessProjectionCandidate.execute (withKeyWidth rest) s incoming
  obtain ⟨q, qp, queries, qFrame⟩ := WitnessQueryCandidate.execute rest p
    fields.queryWeight fields.queryGain fields.queryHeads fields.tokens
  obtain ⟨k, kp, kFrame, latent⟩ := executeWordsCandidate26 M bounds q
    (keep qFrame (by decide) fields.tokens) (keep qFrame (by decide) (raw_key fields))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have keyFrame : Frames (projectedKeyWrites "candidate_") q k := write_frame kFrame
  obtain ⟨n, norm, normalized, nFrame⟩ := WitnessKeyNormalization.candidate rest k latent
    (keep (qFrame.append keyFrame) (by decide) fields.keyGain)
  obtain ⟨a, qr, qrot, aFrame⟩ := WitnessQueryRotation.candidate rest n
    (keep (keyFrame.append nFrame) (by decide) queries)
  obtain ⟨b, kr, krot, bFrame⟩ := KeyRotary.candidate rest a
    (keep (nFrame.append aFrame) (by decide) latent)
  have afterProjection := concatenate_prefix (body := candBody) (offset := 80) (count := 106) prefixRun
    (pin (qp.concat (kp.concat norm)) cand_layout)
  have frames := nFrame.append (aFrame.append bFrame)
  exact ⟨b, concatenate_prefix (body := candBody) (offset := 186) (count := 70)
    afterProjection (pin (qr.concat kr) cand_rotary_layout),
    ⟨keep (keyFrame.append frames) (by decide) queries,
     keep bFrame (by decide) qrot, krot,
     keep (aFrame.append bFrame) (by decide) normalized,
     keep (qFrame.append (keyFrame.append frames)) (by decide) fields.keyHeads,
     keep (qFrame.append (keyFrame.append frames)) (by decide) fields.outputWeight⟩⟩

private theorem ref_input (s : State Word) (input : Inputs s) :
    Inputs (relabel ReferenceParametersSource.names.symm s) :=
  ⟨source_memory rfl input.wq, source_memory rfl input.gq, source_memory rfl input.projQ,
    source_memory rfl input.wk, source_memory rfl input.gk, source_memory rfl input.projK,
    source_memory rfl input.wo, source_memory rfl input.tokens⟩

private theorem expose {s : State Word} {r : RegionName} {n : Nat} {words : Nat → Cell Word}
    (p q : Renaming) (hp : p.regions r = r) (hq : q.regions r = r)
    (data : MemoryAs s r n words) : MemoryAs (relabel q.symm (relabel p s)) r n words :=
  source_memory (names := q) hq (target_memory (names := p) hp data)

private theorem keep_to_rotation {s t : State Word} {r : RegionName} {n : Nat}
    {words : Nat → Cell Word} {writes : List (RegionName × Nat)}
    (frame : Frames writes s t) (away : ∀ w ∈ writes, r ≠ w.1)
    (data : MemoryAs s r n words) :
    MemoryAs (relabel ReferenceRotarySource.names.symm (relabel ReferenceProjectionSource.names t)) r n words :=
  expose ReferenceProjectionSource.names ReferenceRotarySource.names rfl rfl (keep frame away data)

attribute [local irreducible] relabel in
theorem original (rest : Algebra Word) (s : State Word) (incoming : Inputs s) :
    ∃ t, Trace (arithmetic rest) targetCaps (targetRef.take 256) s t ∧ Rotated "" t := by
  let M := witnessRest (withKeyWidth rest)
  let r := ReferenceParametersSource.names
  let p := ReferenceProjectionSource.names
  let rot := ReferenceRotarySource.names
  obtain ⟨u, params, raw⟩ := WitnessProjectionOriginal.execute (withKeyWidth rest) (relabel r.symm s)
    (ref_input s incoming)
  let start := relabel p.symm (relabel r u)
  have packed : Prepared "" start :=
    ⟨expose r p rfl rfl raw.tokens, expose r p rfl rfl raw.queryWeight, expose r p rfl rfl raw.queryGain,
     expose r p rfl rfl raw.queryHeads, expose r p rfl rfl raw.keyWeight, expose r p rfl rfl raw.keyGain,
     expose r p rfl rfl raw.keyHeads, expose r p rfl rfl raw.outputWeight⟩
  obtain ⟨q, qp, queries, qFrame⟩ := WitnessQueryOriginal.execute rest start packed.tokens
    packed.queryWeight packed.queryGain packed.queryHeads
  obtain ⟨k, kp, kFrame, latent⟩ := executeWordsOriginal28 M bounds q
    (keep qFrame (by decide) packed.tokens) (keep qFrame (by decide) (raw_key packed))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have keyFrame : Frames (projectedKeyWrites "") q k := write_frame kFrame
  obtain ⟨n, norm, normalized, nFrame⟩ := WitnessKeyNormalization.original rest k latent
    (keep (qFrame.append keyFrame) (by decide) packed.keyGain)
  let ready := relabel rot.symm (relabel p n)
  have query := keep_to_rotation (keyFrame.append nFrame) (by decide) queries
  obtain ⟨a, qr, qrot, aFrame⟩ := WitnessQueryRotation.original rest ready query
  obtain ⟨b, kr, krot, bFrame⟩ := KeyRotary.original rest a
    (keep aFrame (by decide) (keep_to_rotation nFrame (by decide) latent))
  have initialRun : Trace (arithmetic rest) targetCaps (targetRef.take 80) s (relabel r u) :=
    ReferenceParametersSource.execute (arithmetic rest) s u params
  have mid := ReferenceProjectionSource.execute (arithmetic rest) (relabel r u) n
    (pin (qp.concat (kp.concat norm)) ref_layout)
  have tail := ReferenceRotarySource.execute (arithmetic rest) (relabel p n) b
    (pin (qr.concat kr) rotation_layout)
  have first := concatenate_prefix (body := targetRef) (offset := 80) (count := 106) initialRun mid
  have frozen := aFrame.append bFrame
  have seen := qFrame.append (keyFrame.append nFrame)
  exact ⟨relabel rot b,
    concatenate_prefix (body := targetRef) (offset := 186) (count := 70) first tail,
    ⟨target_memory (names := rot) rfl (keep frozen (by decide) query),
     target_memory (names := rot) rfl (keep bFrame (by decide) qrot),
     target_memory (names := rot) rfl krot,
     target_memory (names := rot) rfl (keep frozen (by decide) (expose p rot rfl rfl normalized)),
     target_memory (names := rot) rfl (keep frozen (by decide) (keep_to_rotation seen (by decide) packed.keyHeads)),
     target_memory (names := rot) rfl (keep frozen (by decide) (keep_to_rotation seen (by decide) packed.outputWeight))⟩⟩

#axiomsClean candidate
#axiomsClean original

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessFront
