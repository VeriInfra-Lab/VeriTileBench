import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.KeyRmsSource.Normalize
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.InputQuerySource.Finish
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.QueryWriteReplay
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidateHeadGradients
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.InputKeyDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.PackKeyGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidateJoins
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.RotarySource.Sum
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.RotarySource.Rotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidateHeadGradientWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.RotaryBackwardReplay
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidatePointwise.AddHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidatePointwise.SelectGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.BackendAgreement

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.GradientContinuation
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp queryWord keyWord one16 sixteen16 sixteen32 inverse16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_wgrad.CandidateFirstPass (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (preserved)
open local_mla_fa4_hd256_absorb_dx
open Arithmetic (withBf16Add withBf16Negate)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 10500000

private abbrev machine := GradientModel.candidate
private abbrev base (rest : Algebra Word) := withBf16Negate (GradientModel.withLiterals rest)
private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := WitnessInput.bounds
private abbrev slice (start len : Nat) := (body.drop start).take len

open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16)
private theorem fromDot {rest : Algebra Word} {s t : State Word} {c : List ComputeStmt}
    (ran : Trace (CandidateArithmetic.backend (base rest)) caps c s t) :
    Trace (machine rest) caps c s t :=
  Eq.mpr (congrArg (fun M => Trace M caps c s t) (BackendAgreement.gradient_model rest)) ran

private theorem fromPoint {rest : Algebra Word} {s t : State Word} {c : List ComputeStmt}
    (ran : Trace (local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateBackward.backend
      (CandidateArithmetic.backwardRest (base rest))) caps c s t) :
    Trace (machine rest) caps c s t :=
  fromDot (Eq.mp (congrArg (fun M => Trace M caps c s t) (CandidateArithmetic.backward_model (base rest))) ran)

structure Projections (s : State Word) : Prop where
  queryRaw : MemoryAs s "candidate_vto_copy_16" 65536 (fun _ => fp sixteen32)
  queryInverse : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16)
  keyRaw : MemoryAs s "candidate_vto_copy_18" 65536 (fun _ => fp sixteen32)
  keyInverse : MemoryAs s "candidate_vrsqrt_1" 256 (fun _ => fp inverse16)
  queryProjection : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)
  queryHeads : MemoryAs s "candidate_vto_copy_2" 524288 (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyProjection : MemoryAs s "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16))
  keyGain : MemoryAs s "candidate_vto_copy_4" 256 (fun _ => bf one16)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16))


structure Heads (s : State Word) : Prop where
  saved : Projections s
  valueHead : Zero16 s "candidate_vadd_8" 524288
  keyHead : Zero16 s "candidate_vadd_9" 524288
  queryHead : Zero16 s "candidate_vadd_10" 524288

structure Ready (s : State Word) : Prop where
  saved : Projections s
  heads : Zero16 s "candidate_vselect_backward" 65536
  key : Zero16 s "candidate_vadd_16" 16384
  query : Zero16 s "candidate_vcat_5" 524288

private theorem heads (rest : Algebra Word) (s : State Word) (joined : Heads s) :
    ∃ t, Trace (machine rest) caps (slice 533 129) s t ∧ Ready t := by
  let names := RotarySource.names
  let cfg := CandidateArithmetic.backwardRest (base rest)
  let dot := CandidateArithmetic.dotRest (base rest)
  obtain ⟨a0, orig, sum⟩ := local_mla_fa4_hd256_absorb_dx.CandidateDense.Stage687.execute_zero
    (GradientModel.withLiterals rest) (relabel names.symm s)
    (source_memory (names := names) (source := "candidate_vcat_8") (by decide +kernel) joined.keyHead)
  have r1 := fromDot (rest := rest) (RotarySource.Sum.transport _ s a0 orig)
  let a := relabel names a0
  have narrow : Zero16 a "candidate_vsum_1" 16384 :=
    target_memory (names := names) (source := "candidate_vsum_3") (by decide +kernel) sum
  obtain ⟨b, rb, vb⟩ := CandidateHeadGradientWords.execute dot .value a
    (keep r1 (by decide +kernel) joined.valueHead) (keep r1 (by decide +kernel) joined.saved.keyHeads)
  have r2 := fromDot (rest := rest) rb
  have throughB := r1.concat r2
  obtain ⟨c, rc, kc⟩ := CandidateHeadGradientWords.execute dot .key b
    (keep throughB (by decide +kernel) joined.keyHead) (keep throughB (by decide +kernel) joined.saved.keyHeads)
  have r3 := fromDot (rest := rest) rc
  obtain ⟨d, rd, heads⟩ := CandidatePointwise.AddHeads.execute cfg c (keep r3 (by decide +kernel) vb) kc
  have r4 := fromPoint (rest := rest) rd
  obtain ⟨e, re, selected⟩ := CandidatePointwise.SelectGradient.execute (withBf16Add cfg) d heads
  have r5 := fromPoint (rest := rest) re
  have middle := r2.concat (r3.concat (r4.concat r5))
  have ready := r1.concat middle
  obtain ⟨t, rt, key, query⟩ := RotaryBackwardReplay.execute (GradientModel.withLiterals rest) (relabel names.symm e)
    (source_memory (names := names) (source := "candidate_vsum_3") (by decide +kernel)
      (keep middle (by decide +kernel) narrow))
    (source_memory (names := names) (source := "candidate_vcat_7") (by decide +kernel)
      (keep ready (by decide +kernel) joined.queryHead))
  have r6 := RotarySource.Rotary.transport (machine rest) e t rt
  have tail := ready.concat r6
  exact ⟨_, pin tail (by rfl),
    ⟨keep tail (by decide +kernel) joined.saved.queryRaw,
     keep tail (by decide +kernel) joined.saved.queryInverse,
     keep tail (by decide +kernel) joined.saved.keyRaw,
     keep tail (by decide +kernel) joined.saved.keyInverse,
     keep tail (by decide +kernel) joined.saved.queryProjection,
     keep tail (by decide +kernel) joined.saved.queryGain,
     keep tail (by decide +kernel) joined.saved.queryHeads,
     keep tail (by decide +kernel) joined.saved.keyProjection,
     keep tail (by decide +kernel) joined.saved.keyGain,
     keep tail (by decide +kernel) joined.saved.keyHeads⟩,
    keep r6 (by decide +kernel) selected,
    target_memory (names := names) (source := "candidate_vadd_19") (by decide +kernel) key,
    target_memory (names := names) (source := "candidate_vcat_11") (by decide +kernel) query⟩

theorem execute (rest : Algebra Word) (initial : State Word) (inputs : Heads initial) :
    ∃ t, Trace (machine rest) caps (slice 533 309) initial t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨s, front, ready⟩ := heads rest initial inputs
  let nm := KeyRmsSource.names
  obtain ⟨a0, raw, grad⟩ := NormalizationReplay.execute rest (relabel nm.symm s)
    (source_memory (names := nm) (source := "candidate_vto_copy_1") (by decide +kernel) ready.saved.keyGain)
    (source_memory (names := nm) (source := "candidate_vto_copy_16") (by decide +kernel) ready.saved.keyRaw)
    (source_memory (names := nm) (source := "candidate_vrsqrt") (by decide +kernel) ready.saved.keyInverse)
    (source_memory (names := nm) (source := "candidate_vmm_10") (by decide +kernel) ready.heads)
  let a := relabel nm a0
  have ra := KeyRmsSource.Normalize.transport (machine rest) s a0 raw
  obtain ⟨b, rb, packed⟩ := PackKeyGradient.execute rest a
    (target_memory (names := nm) (source := "candidate_vto_copy_55") (by decide +kernel) grad)
    (keep ra (by decide +kernel) ready.key)
  have throughB := ra.concat rb
  obtain ⟨c, rc, key⟩ := InputKeyDot.execute rest b packed
    (keep throughB (by decide +kernel) ready.saved.keyProjection)
  have throughC := throughB.concat rc
  let names := InputQuerySource.names
  have keyCell : (relabel names.symm c).mem "candidate_vmm_9" 0 = bf plus16 := by
    change c.mem (names.regions "candidate_vmm_9") 0 = _
    rw [show names.regions "candidate_vmm_9" = "candidate_vmm_5" by decide +kernel]
    exact key
  obtain ⟨t, donor, word⟩ := QueryWriteReplay.execute rest (relabel names.symm c) keyCell
    (source_memory (names := names) (source := "candidate_vcat_11") (by decide +kernel)
      (keep throughC (by decide +kernel) ready.query))
    (source_memory (names := names) (source := "candidate_vto_copy_2") (by decide +kernel)
      (keep throughC (by decide +kernel) ready.saved.queryHeads))
    (source_memory (names := names) (source := "candidate_vto_copy_1") (by decide +kernel)
      (keep throughC (by decide +kernel) ready.saved.queryGain))
    (source_memory (names := names) (source := "candidate_vto_copy_16") (by decide +kernel)
      (keep throughC (by decide +kernel) ready.saved.queryRaw))
    (source_memory (names := names) (source := "candidate_vrsqrt") (by decide +kernel)
      (keep throughC (by decide +kernel) ready.saved.queryInverse))
    (source_memory (names := names) (source := "candidate_vto_copy") (by decide +kernel)
      (keep throughC (by decide +kernel) ready.saved.queryProjection))
  have r := InputQuerySource.Finish.transport (machine rest) c t donor
  have port : names.regions.symm "out" = "out" := by decide +kernel
  exact ⟨_, pin (front.concat (throughC.concat r)) (by rfl), (port ▸ relabel_mem names t "out" 0).trans word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.GradientContinuation
